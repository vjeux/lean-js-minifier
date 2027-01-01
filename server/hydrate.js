// React takes the page over in the browser, where it has the page as it is written. Does it find what it expects, and does the page work afterwards?
import { createElement as h, act } from "react";
import { renderToString } from "react-dom/server";
import { JSDOM } from "jsdom";
import { fellBack } from "./inside.js";
import { dataWith, inReact, withInsides } from "./load.js";

const data = dataWith(12), links = /^(<link rel="preload"[^>]*>)+/;
const theirs = renderToString(h(inReact.default, { data })), ours = renderToString(h(withInsides.default, { data }));
console.log("the HTML is the same:", theirs.replace(links, "") === ours.replace(links, ""), "| images that are preloaded:", theirs.match(links)[0].split("<").length - 1, "and", ours.match(links)[0].split("<").length - 1);
console.log("React had to render after all:", [...fellBack].map(([why, n]) => `${n} times, ${why}`).join("; ") || "nothing");

const { window } = new JSDOM(`<div id="root">${ours}</div>`);
Object.assign(globalThis, { window, document: window.document, IS_REACT_ACT_ENVIRONMENT: true });
const { hydrateRoot } = await import("react-dom/client");
const root = window.document.getElementById("root"), before = root.innerHTML, card = root.querySelector("#p1"), wrong = [];
console.error = (...what) => wrong.push(what.join(" "));
await act(async () => { hydrateRoot(root, h(inReact.default, { data }), { onRecoverableError: (e) => wrong.push(e.message) }); });
console.log("complaints while it hydrates:", wrong.length, "| the elements are the same ones:", root.querySelector("#p1") === card, "| the HTML stays:", root.innerHTML === before);
const button = root.querySelector("button:not([disabled])");
await act(async () => button.click());
console.log("after a click the card is open:", button.closest("li").querySelector("p.short") === null, "| and the button pressed:", button.getAttribute("aria-pressed"));
process.exit(0);
