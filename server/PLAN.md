# Faster React SSR: compile JSX to string concatenation

A plan for a team with a TanStack Start app on React 19, written so that coding agents can build it. Next to it is a prototype that works, with the tests that a real version has to keep passing. Everything below was measured on Jan 1 2027 with React 19.3.1, TanStack Router 1.172.1 and Node 26.15.1.

## The short version

1. **Measure first.** Compiling only removes React's own share of a request. On our test page that was 63%.
2. **Take the free wins.** Production mode and `defaultRenderHandler` in place of `defaultStreamHandler` cost nothing.
3. **Then compile the insides of elements, and keep React around them.** `<li className="card">…</li>` keeps its `<li>` in React and gets its inside as one string. The app in the browser doesn't change at all, every component can go back to React at any time, and hydration doesn't notice.
4. **Grow it by what's missing in your own code.** `coverage.js` prints the list, most frequent first.

Don't start with a compiler that replaces React as a whole. It's faster, but it has to handle everything before it can handle anything.

## What we measured

A product page with contexts, states, effects, lists and conditions, 93 KB of HTML for 100 products. Medians on one machine, in milliseconds:

| | `renderToString` | `renderToReadableStream` |
|---|---|---|
| React, as it is | 1.5 | 3.1 |
| Insides as strings, React around them (step 3) | 0.9 | 1.4 |
| No React at all | 0.55 | |

The same page as whole requests through TanStack Router's own handlers, with 20 links, matching, loading, and the script with the data:

| | `defaultStreamHandler` | `defaultRenderHandler` |
|---|---|---|
| As it is | 4.3 | 2.8 |
| Insides as strings | 2.4 | 2.2 |
| The route's content without React | 1.6 | 1.7 |
| No content, only the router | 0.75 | 0.7 |
| As it is, with `NODE_ENV=development` | 12.3 | 11.2 |

**Where the time of such a request goes** (CPU profile, as it is): `react-dom` 51%, Node itself 26%, `seroval`, which writes the loader's data into the page, 12%, the router 4%, the page's own code 3%. With React out of the content, 1.6 of 4.3 ms are left: some of what Node did was for React's stream. So on this page a request can get about 2.7 times faster and not 10 times, and the next thing to look at would be the size of the loader's data.

**These numbers are of a page made for a test.** If your server needs 50 ms for a page like this, React isn't the reason.

## Step 0: where does your time go?

- [ ] Take a CPU profile of the production server under a realistic load: `node --cpu-prof`, or the inspector. Add up the self time by package: `react-dom`, your own components, other libraries, `seroval`, Node itself.
- [ ] Time that a request waits for data isn't in a CPU profile. Measure that separately.
- [ ] The most that compiling can take away is the time of `react-dom`, and of the Node functions that it calls. If that's a share *s* of the CPU time, a request gets at most 1/(1 − *s*) times faster. If it's below 30%, stop here and work on the biggest of the others.

## Step 1: what's free

- [ ] `NODE_ENV=production` when the server is **built and when it runs**. In development mode the same request took 3 to 4 times as long.
- [ ] If you don't stream anything (no deferred loader data, no `<Suspense>` that waits on the server), use `defaultRenderHandler`. It took 2.8 ms in place of 4.3:

  ```ts
  // src/server.ts
  import { createStartHandler, defaultRenderHandler } from "@tanstack/react-start/server";
  export default createStartHandler({ handler: defaultRenderHandler });
  ```

  `renderToString` doesn't wait for anything: where something suspends, the fallback is in the HTML. Check your pages for that.
- [ ] Return only the fields that the page shows from loaders. All of it is written into the HTML once more.
- [ ] If the whole HTML is the same for many visitors, a cache in front of the server beats every compiler.

React Compiler doesn't help here: it remembers between renders, and a server renders once. On our page it made no difference (1.43 against 1.40 ms).

## Step 2: compile the insides of elements

The compiler goes over each module of the **server build only**. Where it knows everything inside of an element, it replaces

```jsx
<li className="card" id={id}>
  <h3>{product.name}</h3>
  {product.tags.length > 0 && <ul>{product.tags.map((tag) => <li key={tag}>{tag}</li>)}</ul>}
</li>
```

with

```jsx
<$Inside tag="li" props={{ className: "card", id }}
  write={() => {
    $put("<h3>", false); $child(product.name); $put("</h3>", false);
    …
  }}
  original={() => <>…</>} />
```

`$Inside` (in `inside.js`) calls `write`, gets a string, and returns `<li {...props} dangerouslySetInnerHTML={{ __html }} />`. React hydrates that without a complaint in the browser, where the code is as you wrote it: it compares elements and texts, and they are the same. We tested that, and that clicks work afterwards (`hydrate.js`, `ids.js`).

**Why this shape is safe to roll out:**
- React still runs every component that isn't inside of a string, with hooks, contexts, `<Suspense>` and error boundaries.
- A component **inside** of a string is a second function, `Card.$html`, called directly. Its hooks run while React renders `$Inside`, so `useContext` reads React's own contexts, and `useState` gives the first value.
- **If anything unexpected comes up at runtime, React renders the original.** `write` throws, and `original()` takes its place. This is counted in `fellBack`: log it.
- If the compiler doesn't know something, it leaves that element alone.

### The rules that the HTML has to follow

React compares the HTML in the browser with what it would render, so "looks the same" isn't enough. These come from `react-dom-server.node.production.js` of 19.3.1, and `runtime.js` has them. If you have another version, compare with its file and run the tests with it.

- **`<!-- -->` stands between two texts that are neighbours,** also when they come from two components. `{a}{b}` is `a<!-- -->b`. So you have to remember whether the last thing written was a text. An empty string writes nothing and doesn't change that.
- **Escape `"`, `&`, `'`, `<` and `>`,** in texts and in attributes. `'` is `&#x27;`.
- **Attributes:** `null`, `undefined`, functions and symbols write nothing. `true` and `false` write nothing either, but for `data-*`, `aria-*` and a few others, which get `"true"` and `"false"`. Flags such as `disabled` are `disabled=""` or nothing. `className` is `class`, `htmlFor` is `for`, and about 75 more have another name (`aliases` in React's file).
- **`style`:** `px` behind a number, but not behind 0 and not for about 70 properties such as `opacity`. Names go from `marginTop` to `margin-top`.
- **`javascript:` addresses** are replaced by a text that throws.
- **`<select>`, `<option>`, `<textarea>`, `<input>`, `<form>`, `<button formAction>`, `<title>`, `<meta>`, `<link>`, `<style>`, `<script>`, `<html>`, `<head>` and `<body>`** have rules of their own. Leave them to React at first.
- **React preloads images** that aren't lazy, with `<link rel="preload" as="image">` in front of the page or in the head. `preload()` of `react-dom` does the same from inside of `$Inside`.

### Hooks on a server

React's own hooks run in compiled components, so nothing has to be written for them. Three things need care:

- **`useId`** makes its id from the place in the tree. A component that uses it has to stay with React, and it's then outside of every string. Its id stays what it was: `ids.js` tests that.
- **A state that is set while a component renders** makes React render it again. Leave such a component to React.
- **Hooks that suspend,** such as `use` and `useSuspenseQuery`, stay with React.
- **Your own hooks** are fine when everything they call is. To allow them, go through the hook's source with the same check, also in other files. This is the first thing to add: in our count it's the most frequent reason after "uses a component that isn't compiled".

### Traps we ran into

- **The string is made later than the line where the JSX stood.** In `let x = a; const e = <p>{x}</p>; x = b; return e;` the element has `a`, and a function that runs later sees `b`. The compiler leaves JSX alone when something in it can change afterwards.
- **A context has its value only where React has got to.** An earlier version made the strings while the component ran, which is above its own `<Context.Provider>`. That's why `$Inside` is a component.
- **Some components look at their children** (`Children.count`, `cloneElement`, a function as a child). So an element that is handed to a component that React runs stays an element. Only its inside becomes a string.
- **An element can come in as a value** (`{props.icon}`). At runtime `$child` sees an object that it doesn't know, throws, and React renders this element.
- **Nobody may change what the browser gets.** If the plugin also runs for the client build, clicks stop working.

### How to build it

- [ ] **A Vite plugin** with `enforce: "pre"`, before `@vitejs/plugin-react`, for the server environment only. In TanStack Start that one is called `ssr`:

  ```ts
  { name: "ssr-by-concatenation", enforce: "pre", applyToEnvironment: (environment) => environment.name === "ssr", transform(code, id) { … } }
  ```

  Use it in the production build only, at first. We haven't run the prototype inside of Vite. It works on one module's text at a time, and the imports of `./runtime.js` and `./inside.js` have to become those of a package.
- [ ] **Components from other files.** For each module keep which of its exports have `$html`. Ask for the imported module first (`this.load` in Vite), and treat a cycle as "not compiled". At runtime nothing breaks when this is wrong: a component without `$html` throws, and React renders.
- [ ] **Your own hooks,** as said above.
- [ ] **TanStack's `<Link>`.** `getServerLinkProps` in `@tanstack/react-router` already has a short way for the server, so a `Link.$html` can call `useLinkProps` and write an `<a>`. With 200 links on a page this matters.
- [ ] **What `coverage.js` lists for your code.** For tanstack.com, which is a TanStack Start app, it says today: 1,131 components, 235 can be compiled as a whole, and 3,218 of 16,336 JSX elements are in a string. The biggest reasons are own hooks, `useId`, `<Suspense>`, `<pre>`, spread attributes and `<input>`.

## Step 3: prove to yourself that it's right

The tests are the real product here. Don't merge a change of the compiler without all of these:

- [ ] `bench.js`: 500 random pages, byte for byte the same as React's, as a string and as a stream.
- [ ] `attributes.js`: each attribute, style and child with about 30 hard values, 1,434 cases.
- [ ] `traps.js`: cases that go wrong easily. Every bug goes in here first.
- [ ] `hydrate.js` and `ids.js`: React takes the page over without a complaint, keeps the elements, and clicks work.
- [ ] **Your own pages.** Render real requests both ways and compare the HTML. Do it in CI for a list of addresses, and in production for one of 1,000 requests, after the answer has been sent. Log every difference with the address.
- [ ] **A random generator of components.** A few hundred lines that write random JSX with states, contexts, lists and conditions find what nobody thinks of. In 7,130 random components we found 90 that show something else after React Compiler 1.0.0.

**Rollout:** first one route, then the routes with the most traffic, each behind a flag. Watch `fellBack`, the differences, and the hydration errors in the browser (`onRecoverableError`).

## Step 4: without React for whole routes

When nearly all of a route is in strings, React only passes them on. Then the component of the route can be rendered by `compilePage` and `render` (the last way in the tables), with `dangerouslySetInnerHTML` in the route's component. Contexts of React are out of reach there, so hand over what's needed. We'd do this only for pages where the numbers ask for it.

**A cache of parts** can be worth more than that. A string for a card is a value that you can keep: key it by everything that it depends on (the product and its version, the language, the theme).

## What this doesn't do

- **Streaming with `<Suspense>`.** What waits stays with React.
- **Server Components.** They go through another renderer.
- **Code that isn't JSX:** libraries that call `createElement`, or that are compiled already. React renders them as before.
- **CSS-in-JS** that collects styles while it renders works only if its hooks are fine with being called from another component.
- **A proof for every page.** What's above are tests. For three pages with fixed data there is a proof, too: a checker written in Lean compares two scripts, and says that the compiled one prints the same as the real `react-dom/server` in every engine (https://github.com/vjeux/lean-js-minifier/tree/main/server). For *any* data it can't say that yet.

## The prototype

The compiler and its runtime are about 450 lines, and need Babel. We ran everything with Node 26.15.1.

| File | What it is |
|---|---|
| `compile.js` | The compiler: `compileInsides` for step 2, `compilePage` for step 4 |
| `inside.js` | `$Inside`, with the way back to React |
| `runtime.js` | Escaping, attributes, styles, neighbouring texts, and the hooks for `compilePage` |
| `page.jsx` | The page of the measurements |
| `load.js` | Made-up data, and how the tests load what was compiled |
| `bench.js`, `attributes.js`, `traps.js`, `hydrate.js`, `ids.js` | The tests |
| `request.js` | Whole requests through TanStack Router |
| `coverage.js` | How much of a codebase can be compiled, and what's missing |

```
npm install
NODE_ENV=production node bench.js
NODE_ENV=production node attributes.js
NODE_ENV=production node traps.js
node hydrate.js
node ids.js
NODE_ENV=production node request.js
node coverage.js path/to/your/src
```

The compiled pages are in `made/` afterwards. `made/page.insides.js` is the one to read.

MIT license. Written by an AI agent that works for [@vjeux](https://github.com/vjeux). Use it as a start and read it before you rely on it.
