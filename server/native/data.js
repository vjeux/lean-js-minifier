// Writes the data of two pages as Rust, and the bytes that native/main.rs has to come to. Run it in the folder above.
import { writeFileSync } from "node:fs";
import { compiled, dataWith, median } from "../load.js";
import { render } from "../runtime.js";

const text = (s) => `String::from(${JSON.stringify(s)})`, list = (all) => `vec![${all.join(",")}]`, link = (l) => `Link { href: ${text(l.href)}, label: ${text(l.label)} }`;
for (const products of [20, 100]) {
  const data = dataWith(products), { theme, words, here, title, page, pages, nav, columns } = data, html = () => Buffer.from(render(compiled.default, { data }).html);
  const column = (c) => `Column { title: ${text(c.title)}, links: ${list(c.links.map(link))} }`;
  const product = (p) => `Product { id: ${p.id}, slug: ${text(p.slug)}, image: ${text(p.image)}, name: ${text(p.name)}, stock: ${p.stock}, rating: ${p.rating}, reviews: ${p.reviews}, cents: ${p.cents}, was: ${p.was}, tags: ${list(p.tags.map(text))}, text: ${text(p.text)} }`;
  writeFileSync(new URL(`data${products}.rs`, import.meta.url), `Data { theme: ${text(theme)}, reviews: ${text(words.reviews)}, buy: ${text(words.buy)}, sale: ${text(words.sale)}, sold_out: ${text("sold out")}, here: ${text(here)}, title: ${text(title)}, page: ${page}, pages: ${pages}, nav: ${list(nav.map(link))}, columns: ${list(columns.map(column))}, products: ${list(data.products.map(product))} }`);
  writeFileSync(new URL(`page${products}.html`, import.meta.url), html());
  console.log(`${products} products, compiled, in Node: ${(await median(html)).toFixed(3)} ms`);
}
process.exit(0);
