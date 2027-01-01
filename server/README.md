# HTML on a server, without most of React

A prototype: a compiler that turns the JSX of a React page into string concatenation for the server, and pairs of scripts for which it's **proved** that the compiled one prints the same HTML as the real React.

## What is proved

[`tests/server`](../tests/server) has three pages, each with its data, rendered by React DOM 19.3.1, and beside each what the compiler makes of it.

```
lake build facts-check
lake exe facts-check named tests/server/no-product.js tests/server/no-product/*.js
lake exe facts-check named tests/server/one-product.js tests/server/one-product/*.js
lake exe facts-check named tests/server/two-lazy-products.js tests/server/two-lazy-products/*.js
```

With 64 threads these take half a minute, five minutes and one and a quarter.

"The same" means that both scripts print the same text in lean-web's model of V8, SpiderMonkey and JavaScriptCore (`theorem Facts.Page.check_sound` in [lean-web-facts](https://github.com/vjeux/lean-web-facts/blob/main/lean/Facts/Pages/Page.lean)). Nothing is taken for granted of React, of the compiler, or of the bundler.

- **`same-compiled`:** the whole page without React. 13 KB in the place of 310.
- **`same-insides`:** React renders the page, and gets the inside of its elements as texts. That's the way to go for a real app ([PLAN.md](PLAN.md)).
- **`other-…`:** three mistakes that were put in on purpose. The check finds each of them: `&#39;` in the place of `&#x27;`, two texts without `<!-- -->` between them, and a style with `px` behind a number that has no unit.

**What isn't proved:**

- **Each yes is for one page with one set of data.** "For any data" is the next goal ([spec 080](../specs/080-html-on-a-server/spec.md)).
- **The compiler itself.** A mistake of it can't get a yes, but for a page that nobody has checked there are only the tests here.
- **Streams and hydration.** The scripts call `renderToString`. That React takes the page over in a browser is tested (`hydrate.js`, `ids.js`), and not proved.

## The tests

```
npm install
npm test            # 500 random pages, 1,434 hard values, 16 traps, hydration, and the ids of useId, each against React
npm run pairs       # writes tests/server again
NODE_ENV=production node request.js             # whole requests through TanStack Router
node coverage.js path/to/your/src               # how much of a codebase can be compiled, and what is missing
```

[PLAN.md](PLAN.md) says how to use this in an app with TanStack Start, with the numbers and the traps.

## Without Node

`native/` has the page once more, written by hand in Rust, to see what there is to gain. It gives the same bytes. On one machine, in milliseconds:

| | React, as a stream | compiled, in Node | native |
|---|---|---|---|
| 20 products, 21 KB | 0.7 | 0.28 | 0.016 |
| 100 products, 93 KB | 3.1 | 0.68 | 0.07 |

```
node native/data.js && rustc -O --edition 2021 native/main.rs -o native/page && ./native/page
```

Nothing is proved of that one. [`executable/`](executable/README.md) has executables that are proved: for pages whose data is fixed they write what React's script writes, and one more reads a name and writes a page with it, for every name. [Spec 080](../specs/080-html-on-a-server/spec.md) says how it goes on: with one function in Lean between React and the machine code, and a theorem on each side of it.
