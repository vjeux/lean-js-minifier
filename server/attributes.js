// Each attribute, style and child with values that are hard: is the HTML the same as React's? And does the compiler leave to React what it doesn't know?
import { createElement as h } from "react";
import { renderToStaticMarkup, renderToString } from "react-dom/server";
import { compilePage } from "./compile.js";
import { withReact } from "./load.js";
import { render } from "./runtime.js";
import { mkdirSync, writeFileSync } from "node:fs";

const values = ["", " ", "a&b<c>\"d'", "x", "0", "01", "true", 0, -0, 1, -1.5, 1e21, NaN, Infinity, 10n, true, false, null, undefined, [], [1, "a", null, [true, "b"]], ["", "x"], "javascript:alert(1)", " java\nscript:alert(1)", "JAVASCRIPT:x", "/a?b=1&c=2", "é★\u{1F600}", "\n"];
const names = ["className", "htmlFor", "tabIndex", "id", "title", "alt", "type", "name", "role", "dir", "lang", "rel", "target", "width", "height", "data-x", "aria-label", "contentEditable", "spellCheck", "draggable", "disabled", "hidden", "open", "required", "readOnly", "inert", "href", "srcSet", "colSpan", "dateTime", "viewBox", "xmlns", "fill", "d", "media", "sizes", "placeholder", "loading", "autoComplete", "async", "controls", "loop"];
const styles = [{}, { color: "red" }, { marginTop: 8, opacity: 0.5, zIndex: 0, lineHeight: 2 }, { width: 0, height: "" , top: null, left: true }, { "--x": 3, WebkitLineClamp: 3, msTransform: "a", backgroundColor: " <&\"> " }, { flexGrow: 1, fontWeight: 700, order: -1, borderTopWidth: 1.5, gridRow: 2, transform: "rotate(1deg)" }];
const source = `
${names.map((n, i) => `export const A${i} = ({ v }) => <a ${n}={v}>x</a>;`).join("\n")}
${["href", "src"].map((n, i) => `export const U${i} = ({ v }) => <p ${n === "src" ? "title" : n}={v} data-y="1" />;`).join("\n").replace("<p href={v}", "<a href={v}")}
export const S = ({ v }) => <i style={v} className="s" />;
export const C0 = ({ v }) => <b>{v}</b>;
export const C1 = ({ v }) => <b>a{v}b</b>;
export const C2 = ({ v }) => <b>{v}{v}</b>;
export const C3 = ({ v }) => <b>{v ? "yes" : <i>{v}</i>}{v && <u>{v}</u>}!</b>;
export const C4 = ({ v }) => <><C0 v={v} />{v}<C5 v={v}>{v}</C5><C5 v={v}> t {v}</C5></>;
export const C5 = ({ v, children }) => <>{v}{children}{[v, "z"].map((x, i) => <span key={i}>{x}</span>)}</>;
export const C6 = ({ v }) => <p>
  a  b   {v}
  c {" "}
  <i/> {" d "}  {v}
</p>;
`;
const React = await withReact(source, "attributes.react.js"), { code, reasons } = compilePage(source);
mkdirSync(new URL("./made/", import.meta.url), { recursive: true });
writeFileSync(new URL("./made/attributes.compiled.js", import.meta.url), code.replaceAll('from "./runtime.js"', 'from "../runtime.js"'));
const Ours = await import("./made/attributes.compiled.js");
let same = 0, threw = 0, wrong = 0;
const said = (f) => { try { return f(); } catch (e) { return e; } };
for (const name of Object.keys(React)) for (const v of name === "S" ? styles : values) {
  const theirs = said(() => renderToString(h(React[name], { v }))), ours = said(() => render(Ours[name], { v }).html);
  if (theirs === ours) same++;
  else if (ours instanceof Error) threw++; // (the page would be rendered by React)
  else { wrong++; if (wrong < 9) console.log("WRONG", name, String(v), "\n  React", theirs, "\n  ours ", ours); }
}
console.log(`${same} times the same, ${threw} times an error of ours, ${wrong} times wrong; needs React: ${Object.values(reasons).filter(Boolean).length}`);

const left = { "a hook that isn't known": "const A = () => { const id = useId(); return <p id={id} />; }", "a spread": "const A = (p) => <p {...p} />", "an element with rules of its own": "const A = () => <select><option>a</option></select>", "a component from elsewhere": "const A = () => <B />",
  "one that uses such a one": "const A = () => <C />; const C = () => <B />", "a state that is set while it renders": "function A() { const [n, set] = useState(0); if (n < 3) set(n + 1); return <p>{n}</p>; }", "JSX in a variable": "const A = () => { const x = <p />; return x; }", "an attribute that isn't known": "const A = () => <p foo={1} />", "a class's `this`": "function A() { return <p>{this.x}</p>; }" };
for (const [what, text] of Object.entries(left)) console.log(compilePage(text).reasons.A ? "stays with React:" : "COMPILED, and shouldn't be:", what, "-", compilePage(text).reasons.A);
process.exit(wrong > 0 ? 1 : 0);
