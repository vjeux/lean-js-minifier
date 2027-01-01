// Cases that go wrong easily, each against React. When a new one is found, it goes in here first.
import { createElement as h } from "react";
import { renderToString } from "react-dom/server";
import { compileInsides } from "./compile.js";
import { withReact } from "./load.js";

const cases = {
  "expressions run in the order that they stand in": "() => { const log = [], say = (x) => { log.push(x); return x; }; return <div><p title={say('a')}>{say('b')}<b>{say('c')}</b></p><p>{log.join()}</p></div>; }",
  "a variable that is set again after the JSX": "() => { let x = 'early'; const e = <div><p>{x}<b>{x}</b></p></div>; x = 'late'; return e; }",
  "a list that grows after the JSX": "() => { const list = [1]; const e = <div><p>{list}<b>{list.length}</b></p></div>; list.push(2); return e; }",
  "a component that counts its children": "() => <div><p><Count><b>x</b></Count></p><Count><i><u>y</u></i></Count></div>",
  "a component that changes its child": "() => <div><Clone><b><i>x</i></b></Clone></div>",
  "a function as a child": "() => <div><Calls>{(n) => <b>{n}</b>}</Calls></div>",
  "an element that comes as a prop": "({ element }) => <div><p>{element}</p></div>",
  "a context that a parent sets": "() => <Name.Provider value='inner'><div><p><Hello/></p></div></Name.Provider>",
  "a state that is set while it renders": "() => { const [n, set] = useState(0); if (n < 2) set(n + 1); return <div><p>{n}<b>{n}</b></p></div>; }",
  "a component that throws": "() => <div><p><b>{(() => { throw Error('mine'); })()}</b></p></div>",
  "a text that begins with a newline in <pre>": "() => <div><p><b>1</b></p><pre>{'\\na'}</pre></div>",
  "0 and NaN in front of &&": "() => <div><p>{0 && <b/>}{NaN && <b/>}{'' && <b/>}<b>1</b></p></div>",
  "what is no child": "() => <div><p>{true}{null}{undefined}{[]}{[null, 'a', ['b', 2]]}<b>1</b></p></div>",
  "attributes of SVG": "() => <div><svg viewBox='0 0 1 1'><path d='M0 0' strokeWidth={2} fill='none'/></svg></div>",
  "attributes that are spread": "(p) => <div {...p}><p><b>1</b></p></div>",
  "lists in lists": "() => <div>{[1, 2].map((a) => <ul key={a}>{[3, 4].map((b) => <li key={b}>{a}{b}</li>)}</ul>)}</div>",
};
const names = Object.keys(cases), source = `import { Children, cloneElement, createContext, useContext, useState } from "react";
const Name = createContext("outer"), Hello = () => <i>{useContext(Name)}<u>!</u></i>;
const Count = ({ children }) => <p>{Children.count(children)}{children}</p>, Clone = ({ children }) => <p>{cloneElement(children, { className: "more" })}</p>, Calls = ({ children }) => <p>{children(1)}</p>;
${names.map((name, i) => `export const Case${i} = ${cases[name]};`).join("\n")}`;
const before = await withReact(source, "traps.react.js"), after = await withReact(compileInsides(source).code, "traps.insides.js");
const said = (f) => { try { return f(); } catch (e) { return "throws " + e.message; } };
let wrong = 0;
names.forEach((name, i) => {
  const props = i === names.indexOf("attributes that are spread") ? { id: "a", title: "b" } : { element: h("b", null, "an element") };
  const theirs = said(() => renderToString(h(before["Case" + i], props))), ours = said(() => renderToString(h(after["Case" + i], props)));
  if (theirs !== ours) { wrong++; console.log(`WRONG: ${name}\n  React ${theirs}\n  ours  ${ours}`); }
});
console.log(`${names.length - wrong} of ${names.length} traps are right`);
process.exit(wrong > 0 ? 1 : 0);
