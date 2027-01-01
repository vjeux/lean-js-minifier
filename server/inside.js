// What `compileInsides` needs beside runtime.js. Here React runs, and compiled components use React's own hooks and contexts.
import { createElement } from "react";
import { preload } from "react-dom";
import { render } from "./runtime.js";

/** How often each reason came up. Look at this in production: each one is an element that React had to render after all. */
export const fellBack = new Map();

/** An element whose inside is one text, or what was written there if the text can't be made. An error of the program itself comes again when React renders it, so error boundaries see it. */
export function Inside({ tag, props, write, original }) {
  try {
    const { html, images } = render(write);
    for (const src of images) preload(src, { as: "image" });
    return createElement(tag, { ...props, children: undefined, dangerouslySetInnerHTML: { __html: html } });
  } catch (e) {
    fellBack.set(String(e?.message ?? e), (fellBack.get(String(e?.message ?? e)) ?? 0) + 1);
    return createElement(tag, props, original());
  }
}

/** A component inside of such a text. */
export const component = (Component, props) => {
  if (typeof Component.$html !== "function") throw Error(`<${Component.displayName ?? Component.name}> isn't compiled`);
  Component.$html(props);
};
