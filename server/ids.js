// An id of `useId` comes from the place in the tree. Does it stay the same beside, in and around an element whose inside is a text? The browser has the code as it is written.
import { createElement as h, act } from "react";
import { renderToString } from "react-dom/server";
import { JSDOM } from "jsdom";
import { compileInsides } from "./compile.js";
import { fellBack } from "./inside.js";
import { withReact } from "./load.js";

const source = `import { useId, useContext, createContext, Suspense, useState } from "react";
const C = createContext("outside");
const Id = ({ children }) => { const id = useId(); return <label id={id}><b>in</b>{children}</label>; };
const Plain = ({ n, children }) => <div className="plain"><i>{n}</i><p>{children}</p></div>;
const Said = () => <em><u>{useContext(C)}</u></em>;
const Opens = ({ text }) => { const [open, setOpen] = useState(false); return <div><button onClick={() => setOpen(!open)}><b>open</b></button><p>{open ? <u>{text}</u> : null}</p></div>; };
const Wrap = ({ children }) => { const id = useId(); return <section id={id}><header><b>h</b></header>{children}</section>; };
export default () => <C.Provider value="inside"><main>
  <Id/><Plain n={1}>text</Plain><Id><Plain n={2}>x<b>y</b></Plain></Id>
  <Wrap><ul>{[1, 2, 3].map((n) => <li key={n}><Plain n={n}>a</Plain><Id/></li>)}</ul><div><Said/><span>a<b>b</b></span></div></Wrap>
  <Suspense fallback={<p><b>waits</b></p>}><div><p><Said/></p></div></Suspense>
  <div><p><b>1</b></p><Opens text="it opens"/></div><Id/>
</main></C.Provider>;`;
const before = await withReact(source, "ids.react.js"), { code, elements } = compileInsides(source), after = await withReact(code, "ids.insides.js");
const theirs = renderToString(h(before.default)), ours = renderToString(h(after.default));
const ids = (html) => [...html.matchAll(/id="([^"]*)"/g)].map((m) => m[1]).join(" ");
console.log(`${elements.compiled} of ${elements.all} elements are in a text | the HTML is the same:`, theirs === ours, "| the ids:", ids(theirs) === ids(ours) ? ids(ours) : ids(theirs) + " and " + ids(ours), "| fell back:", [...fellBack.keys()].join() || "nothing");
const { window } = new JSDOM(`<div id="root">${ours}</div>`), wrong = [];
Object.assign(globalThis, { window, document: window.document, IS_REACT_ACT_ENVIRONMENT: true });
const { hydrateRoot } = await import("react-dom/client"), root = window.document.getElementById("root");
console.error = (...what) => wrong.push(what.join(" "));
await act(async () => { hydrateRoot(root, h(before.default), { onRecoverableError: (e) => wrong.push(e.message) }); });
await act(async () => root.querySelector("button").click());
console.log("complaints:", wrong.length, wrong[0]?.slice(0, 300) ?? "", "| after a click:", root.querySelector("button").parentElement.querySelector("u")?.textContent);
process.exit(0);
