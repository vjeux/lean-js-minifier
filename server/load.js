// Loads a module that is made while this runs, in the way that the folder has for its own.
import { transformSync } from "@babel/core";
import react from "@babel/preset-react";
import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { compileInsides, compilePage } from "./compile.js";

const write = async (name, code) => { const file = new URL("./made/" + name, import.meta.url); mkdirSync(new URL("./made/", import.meta.url), { recursive: true }); writeFileSync(file, code.replaceAll('from "./runtime.js"', 'from "../runtime.js"').replaceAll('from "./inside.js"', 'from "../inside.js"')); return import(file); };
export const source = readFileSync(new URL("./page.jsx", import.meta.url), "utf8");
export const withReact = (code, name) => write(name, transformSync(code, { babelrc: false, configFile: false, filename: name, presets: [[react, { runtime: "automatic", development: false }]] }).code);
export const inReact = await withReact(source, "page.react.js");
const page = compilePage(source), insides = compileInsides(source);
export const { reasons } = page, { elements } = insides;
export const compiled = await write("page.compiled.js", page.code), withInsides = await withReact(insides.code, "page.insides.js");

// Made-up data with all that has to be escaped.
let seed = 7;
const random = (n) => (seed = (seed * 48271) % 2147483647) % n;
const word = () => ["red", "warm & dry", "wool", '"soft"', "new", "light", "it's", "blue <b>", "", "cotton"][random(10)];
const words = (n) => Array.from({ length: n }, word).join(" ");
export const dataWith = (products) => ({
  theme: "dark", words: { reviews: "reviews", buy: "Add to cart", sale: "Sale" }, here: "/c/3", title: "Products & more", page: 2, pages: 9,
  nav: Array.from({ length: 8 }, (_, i) => ({ href: "/c/" + i, label: words(1) })),
  columns: Array.from({ length: 4 }, (_, i) => ({ title: words(2) + i, links: Array.from({ length: 6 }, (_, j) => ({ href: `/f/${i}/${j}`, label: words(2) })) })),
  products: Array.from({ length: products }, (_, i) => ({
    id: i, slug: "p-" + i, image: `/img/${i}.webp?w=320&q=75`, name: words(3), stock: random(5), rating: random(6), reviews: random(900), cents: 99 + random(20000),
    was: random(3) ? 0 : 30000 + random(9000), tags: Array.from({ length: random(4) }, (_, j) => word() + j), text: words(20),
  })),
});
export const median = async (f, seconds = 2) => {
  const all = [], end = performance.now() + seconds * 1000;
  while (performance.now() < end || all.length < 40) { const from = performance.now(); await f(); all.push(performance.now() - from); }
  const late = all.slice(all.length >> 1).sort((a, b) => a - b); // (the first half warms up)
  return late[late.length >> 1];
};
