// Makes the scripts in ../tests/server: a page with its data, rendered by the real React, and beside it the same page compiled. Each prints its HTML, and nothing else.
// The page in language.jsx gets its data from outside: the scripts ask `answer()` for a text.
// A file that begins with `same` has to print the same as React's in every engine, and one that begins with `other` has a mistake that the checker must find.
import { build } from "esbuild";
import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { createRequire } from "node:module";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import { runInNewContext } from "node:vm";
import { compileInsides, compilePage } from "./compile.js";
import { dataWith } from "./load.js";

const here = dirname(fileURLToPath(import.meta.url)), out = join(here, "../tests/server"), react = dirname(createRequire(import.meta.url).resolve("react-dom/package.json"));
const page = readFileSync(join(here, "page.jsx"), "utf8"), lazy = page.replace("<img src=", '<img loading="lazy" src=');
if (lazy === page) throw Error("page.jsx has no image");

// The part of React's server code that makes one text. The other part writes streams, and asks for more than JavaScript has.
const reactWith = (props) => `import { createElement } from "react"; import { renderToString } from "${react}/cjs/react-dom-server-legacy.browser.production.js"; import Page from "page";
print(renderToString(createElement(Page, ${props})));`;
const withReact = (data) => reactWith(`{ data: ${data} }`);
const alone = (data) => `import { escape, render } from "./runtime.js"; import Page from "page";
const { html, images } = render(Page, { data: ${data} });
print(images.map((src) => '<link rel="preload" as="image" href="' + escape(src) + '"/>').join("") + html);`;

/** One script of an entry and the module \`page\`. */
const bundle = async (entry, source) => {
  const plugin = { name: "page", setup(b) { b.onResolve({ filter: /^page$/ }, () => ({ path: "page", namespace: "page" })); b.onLoad({ filter: /.*/, namespace: "page" }, () => ({ contents: source, loader: "jsx", resolveDir: here })); } };
  const { outputFiles } = await build({
    stdin: { contents: entry, resolveDir: here, loader: "js" }, bundle: true, write: false, format: "iife", target: "esnext", jsx: "automatic", plugins: [plugin], logLevel: "error",
    define: { "process.env.NODE_ENV": '"production"' },
    // What a server has beside JavaScript, as far as React asks for it here.
    banner: { js: "((reportError, __REACT_DEVTOOLS_GLOBAL_HOOK__) => {" }, footer: { js: "})((error) => { throw error; }, undefined);" },
  });
  return outputFiles[0].text;
};
const prints = (script) => { const lines = []; runInNewContext(script, { print: (line) => lines.push(String(line)) }); return lines.join("\n"); };
const change = (script, from, to) => { if (script.split(from).length !== 2) throw Error(`${JSON.stringify(from)} isn't there once`); return script.replace(from, () => to); };

const write = async (name, source, products, others) => {
  const data = JSON.stringify(dataWith(products)), theirs = await bundle(withReact(data), source), compiled = await bundle(alone(data), compilePage(source).code);
  const all = { "same-compiled": compiled, ...(await others(data, compiled)) };
  mkdirSync(join(out, name), { recursive: true });
  writeFileSync(join(out, name + ".js"), theirs);
  for (const [other, script] of Object.entries(all)) {
    if ((prints(script) === prints(theirs)) !== other.startsWith("same")) throw Error(`${name}/${other} doesn't do what its name says`);
    writeFileSync(join(out, name, other + ".js"), script);
  }
  console.log(`${name}: ${prints(theirs).length} characters of HTML; React's script has ${theirs.length}, ${Object.entries(all).map(([other, script]) => `${other} ${script.length}`).join(", ")}`);
};
const nothing = async () => ({});
await write("no-product", page, 0, nothing);
await write("one-product", page, 1, async (_, compiled) => ({
  "other-quote": change(compiled, '"&#x27;"', '"&#39;"'), // (the same character for a browser, and another text for React)
  "other-separator": change(compiled, '"<!-- -->" + escaped', "escaped"),
  "other-unit": change(compiled, "!unitless.has(key) && ", ""),
}));
// With images that aren't lazy React's `preload` writes the attributes of its links in another order, which no browser minds. So this page has lazy ones.
await write("two-lazy-products", lazy, 2, async (data) => ({ "same-insides": await bundle(withReact(data), compileInsides(lazy).code) }));

// A page for every text. The checker says what it prints as a function of the text, and `other-…` have to print something else for at least one.
const language = readFileSync(join(here, "language.jsx"), "utf8"), theirs = await bundle(reactWith("{ language: answer() }"), language);
const compiled = await bundle(`import { render } from "./runtime.js"; import Page from "page"; print(render(Page, { language: answer() }).html);`, compilePage(language).code);
const all = { "same-compiled": compiled, "other-language": change(compiled, '=== "fr"', '=== "FR"'), "other-separator": change(compiled, '"<!-- -->" + escaped', "escaped") };
const printsFor = (script, text) => { const lines = []; runInNewContext(script, { answer: () => text, print: (line) => lines.push(String(line)) }); return lines.join("\n"); };
const texts = ["", "de", "fr", "en", "DE", "FR", "de ", "<b>", "é"];
mkdirSync(join(out, "language"), { recursive: true });
writeFileSync(join(out, "language.js"), theirs);
for (const [other, script] of Object.entries(all)) {
  if (texts.every((text) => printsFor(script, text) === printsFor(theirs, text)) !== other.startsWith("same")) throw Error(`language/${other} doesn't do what its name says`);
  writeFileSync(join(out, "language", other + ".js"), script);
}
console.log(`language: React's script has ${theirs.length}, ${Object.entries(all).map(([other, script]) => `${other} ${script.length}`).join(", ")}`);
