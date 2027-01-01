// Is the HTML the same as React's, byte for byte? And how long does each way take?
import { createElement as h, version } from "react";
import { renderToReadableStream, renderToString } from "react-dom/server";
import { fellBack } from "./inside.js";
import { compiled, dataWith, elements, inReact, median, reasons, withInsides } from "./load.js";
import { render } from "./runtime.js";

// React puts the links that preload images in front of the page, and writes the attributes of a link in another order when `preload` made it.
const links = /^(<link rel="preload"[^>]*>)+/;
const split = (html) => { const [first = ""] = html.match(links) ?? []; return [html.slice(first.length), [...first.matchAll(/href="([^"]*)"/g)].map((m) => m[1].replaceAll("&amp;", "&")).join("\n")]; };
const streamed = async (Page, data) => { const stream = await renderToReadableStream(h(Page, { data })); await stream.allReady; return new Response(stream).text(); };
const ways = {
  react: (data) => renderToString(h(inReact.default, { data })),
  "react, as a stream": (data) => streamed(inReact.default, data),
  "insides as texts": (data) => renderToString(h(withInsides.default, { data })),
  "insides as texts, as a stream": (data) => streamed(withInsides.default, data),
  "no react at all": (data) => render(compiled.default, { data }).html,
};

console.log(`components that need React: ${Object.values(reasons).filter(Boolean).length} of ${Object.keys(reasons).length}; JSX elements that are in a text: ${elements.compiled} of ${elements.all}`);
for (let i = 0; i < 500; i++) {
  const data = dataWith(i % 30), [theirs, theirLinks] = split(ways.react(data)), { html, images } = render(compiled.default, { data });
  const all = { "no react at all": [html, images.join("\n")], "insides as texts": split(ways["insides as texts"](data)) };
  if (i % 10 === 0) for (const name of ["react, as a stream", "insides as texts, as a stream"]) all[name] = split(await ways[name](data));
  for (const [name, [ours, ourLinks]] of Object.entries(all)) if (ours !== theirs || ourLinks !== theirLinks) { console.log(`page ${i} is another one with “${name}”`); process.exit(1); }
}
console.log(`500 random pages are the same in every way, byte for byte (React ${version}, Node ${process.version})`);
console.log("React had to render after all:", [...fellBack.keys()].join("; ") || "nothing");
for (const products of [20, 100]) {
  const data = dataWith(products), times = {};
  for (const [name, way] of Object.entries(ways)) times[name] = await median(() => way(data));
  console.log(`${products} products, ${Math.round(ways["no react at all"](data).length / 1024)} KB: ` + Object.entries(times).map(([name, ms]) => `${name} ${ms.toFixed(2)} ms`).join(", "));
}
