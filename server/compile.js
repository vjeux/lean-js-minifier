// A prototype of the compiler. It turns JSX into statements that write HTML, in two ways:
//
// - `compileInsides`: React renders the page as before, and gets the inside of an element as one text wherever all of it can be compiled.
// - `compilePage`: each component becomes a function that writes HTML, and there is no React at all. It shows how much there is to gain.
//
// It never guesses. What it doesn't know is an error, and then the JSX around it stays with React.
import { transformSync, types as t } from "@babel/core";
import { escape } from "./runtime.js";

const hooks = new Set(["useCallback", "useContext", "useDebugValue", "useDeferredValue", "useEffect", "useImperativeHandle", "useInsertionEffect", "useLayoutEffect", "useMemo", "useReducer", "useRef", "useState", "useSyncExternalStore", "useTransition"]);
const fromReact = new Set([...hooks, "createContext", "memo"]);

// ## What React writes for an attribute (pushAttribute in react-dom-server). A name that isn't here keeps the component on React.
const renamed = { className: "class", htmlFor: "for", tabIndex: "tabindex", crossOrigin: "crossorigin", strokeWidth: "stroke-width", strokeLinecap: "stroke-linecap", strokeLinejoin: "stroke-linejoin", strokeDasharray: "stroke-dasharray", fillRule: "fill-rule", clipRule: "clip-rule", fillOpacity: "fill-opacity", stopColor: "stop-color" };
const plain = new Set([...Object.values(renamed), "id", "title", "alt", "type", "name", "role", "dir", "lang", "rel", "target", "width", "height", "placeholder", "media", "sizes", "srcSet", "loading", "viewBox", "d", "fill", "xmlns", "colSpan", "autoComplete", "dateTime", "stroke", "cx", "cy", "r", "x", "y", "x1", "x2", "y1", "y2", "rx", "ry", "points", "transform", "offset"]);
const withBooleans = new Set(["contentEditable", "spellCheck", "draggable"]);
const flags = new Set(["disabled", "hidden", "open", "required", "readOnly", "async", "defer", "controls", "loop", "noValidate", "reversed", "inert"]);
// Elements that need nothing of their own. select, option, textarea, input, form, button with an action, title, meta, link, style, script, html, head and body have rules that aren't here.
const elementsWithoutRules = new Set("a abbr address article aside b blockquote br button cite code dd del details dfn div dl dt em figcaption figure footer h1 h2 h3 h4 h5 h6 header hr i img ins kbd label li main mark nav ol p path q s samp section small span strong sub summary sup svg g circle ellipse line polygon polyline rect defs stop linearGradient table tbody td tfoot th thead time tr u ul var wbr".split(" "));
const selfClosing = new Set(["br", "hr", "img", "wbr"]);

class NeedsReact extends Error {}
const needsReact = (node, why) => { throw new NeedsReact(`line ${node.loc?.start.line}: ${why}`); };
const call = (name, ...args) => t.expressionStatement(t.callExpression(t.identifier("$" + name), args));
const text = (value) => t.stringLiteral(value);

/** A text between tags, as JSX has it: lines are trimmed and joined with one space. */
const jsxText = (raw) => {
  const lines = raw.split(/\r\n|\n|\r/);
  const last = Math.max(0, lines.findLastIndex((line) => /[^ \t]/.test(line)));
  let out = "";
  lines.forEach((line, i) => {
    let s = line.replace(/\t/g, " ");
    if (i !== 0) s = s.replace(/^ +/, "");
    if (i !== lines.length - 1) s = s.replace(/ +$/, "");
    if (s !== "") out += i === last ? s : s + " ";
  });
  return out;
};

/** The statements that write some JSX. Neighbours that are known become one text. `state` says whether the last thing written is a text: true, false, or undefined where nobody knows. */
class Writer {
  static withReact = false; // whether React runs the component around this, and its hooks
  constructor(state) { this.statements = []; this.state = state; this.html = ""; }
  known(html, state) { this.html += html; this.state = state; }
  flush() { if (this.html !== "") { this.statements.push(call("put", text(this.html), t.booleanLiteral(this.state))); this.html = ""; } }
  statement(node, state) { this.flush(); this.statements.push(node); this.state = state; }
  /** An attribute: it is no text, and doesn't change what stood last. */
  attribute(node) { const state = this.state; this.state = false; this.flush(); this.statements.push(node); this.state = state; }
  block() { this.flush(); return t.blockStatement(this.statements); }

  text(value) {
    if (value === "") return;
    if (this.state === undefined) this.statement(call("text", text(escape(value))), true);
    else this.known((this.state ? "<!-- -->" : "") + escape(value), true);
  }

  /** What stands in braces between tags, or comes out of a component. */
  child(e) {
    while (t.isParenthesizedExpression(e)) e = e.expression;
    if (t.isJSXEmptyExpression(e) || t.isNullLiteral(e) || t.isBooleanLiteral(e) || t.isIdentifier(e, { name: "undefined" })) return;
    if (t.isJSXElement(e)) return this.element(e);
    if (t.isJSXFragment(e)) return this.children(e.children);
    if (t.isStringLiteral(e)) return this.text(e.value);
    if (t.isNumericLiteral(e)) return this.text("" + e.value);
    if (t.isConditionalExpression(e)) return this.either(e.test, e.consequent, e.alternate);
    if (t.isLogicalExpression(e, { operator: "&&" })) {
      const left = t.identifier("$left"); // (a value that is no "yes" is a child itself: 0 && <p/> shows 0)
      const [yes, no] = this.branches((w) => w.child(e.right), (w) => w.child(left));
      return this.statement(t.blockStatement([t.variableDeclaration("const", [t.variableDeclarator(left, e.left)]), t.ifStatement(left, yes, no)]), undefined);
    }
    const map = t.isCallExpression(e) && t.isMemberExpression(e.callee, { computed: false }) && e.callee.property.name === "map" && e.arguments.length === 1 && e.arguments[0];
    if (map && t.isArrowFunctionExpression(map) && map.params.length <= 2) {
      const body = new Writer(undefined);
      if (t.isBlockStatement(map.body)) body.statements = new Returns(map.body).body.body; else body.child(map.body);
      return this.statement(call("each", e.callee.object, t.arrowFunctionExpression(map.params, body.block())), undefined);
    }
    if (hasJsx(e)) needsReact(e, `JSX inside of ${e.type}`);
    this.statement(call("child", e), undefined);
  }
  branches(...each) { return each.map((write) => { const w = new Writer(this.state); write(w); return w.block(); }); }
  either(test, a, b) { this.flush(); const [yes, no] = this.branches((w) => w.child(a), (w) => w.child(b)); this.statement(t.ifStatement(test, yes, no), undefined); }
  children(nodes) {
    for (const node of nodes) {
      if (t.isJSXText(node)) this.text(jsxText(node.value));
      else if (t.isJSXExpressionContainer(node)) this.child(node.expression);
      else if (t.isJSXSpreadChild(node)) needsReact(node, "{...children}");
      else this.child(node);
    }
  }

  element(node) {
    const { name, attributes } = node.openingElement;
    if (t.isJSXMemberExpression(name)) {
      if (Writer.withReact) needsReact(node, `<${name.object.name}.${name.property.name}>`);
      if (name.property.name !== "Provider" || attributes.length !== 1 || attributes[0].name?.name !== "value") needsReact(node, "a component that is a property of something");
      const body = new Writer(undefined);
      body.children(node.children);
      return this.statement(call("provide", t.identifier(name.object.name), valueOf(attributes[0]), t.arrowFunctionExpression([], body.block())), undefined);
    }
    if (!t.isJSXIdentifier(name)) needsReact(node, "a name with a colon");
    if (/^[a-z]/.test(name.name)) return this.tag(node, name.name, attributes);
    Writer.uses.add(name.name);
    if (!Writer.isCompiled(name.name)) needsReact(node, `<${name.name}> isn't compiled`);
    const props = [];
    for (const a of attributes) {
      if (t.isJSXSpreadAttribute(a)) needsReact(a, "{...props}");
      if (a.name.name === "ref") needsReact(a, "a ref on a component");
      if (a.name.name !== "key") props.push(t.objectProperty(text(a.name.name), valueOf(a)));
    }
    const inside = node.children.filter((c) => !(t.isJSXText(c) && jsxText(c.value) === "") && !t.isJSXEmptyExpression(c.expression));
    if (inside.length === 1 && t.isJSXText(inside[0])) props.push(t.objectProperty(text("children"), text(jsxText(inside[0].value))));
    else if (inside.length === 1 && t.isJSXExpressionContainer(inside[0]) && !hasJsx(inside[0])) props.push(t.objectProperty(text("children"), inside[0].expression));
    else if (inside.length > 0) {
      const body = new Writer(undefined);
      body.children(node.children);
      props.push(t.objectProperty(text("children"), t.callExpression(t.identifier("$children"), [t.arrowFunctionExpression([], body.block())])));
    }
    const component = t.identifier(name.name), its = t.objectExpression(props);
    this.statement(Writer.withReact ? call("component", component, its) : t.expressionStatement(t.callExpression(component, [its])), undefined);
  }

  tag(node, tag, attributes) {
    if (!elementsWithoutRules.has(tag)) needsReact(node, `<${tag}>`);
    const names = attributes.map((a) => a.name?.name);
    if (new Set(names).size !== names.length) needsReact(node, "an attribute that is there twice");
    this.known("<" + tag, false);
    for (const a of attributes) this.attributeOf(a, tag, names);
    if (selfClosing.has(tag)) { if (node.children.length > 0) needsReact(node, `children of <${tag}>`); return this.known("/>", false); }
    this.known(">", false);
    this.children(node.children);
    this.known(`</${tag}>`, false);
  }

  attributeOf(a, tag, names) {
    if (t.isJSXSpreadAttribute(a)) needsReact(a, "{...attributes}");
    if (t.isJSXNamespacedName(a.name)) needsReact(a, "an attribute with a colon");
    const name = a.name.name, value = valueOf(a), html = renamed[name] ?? name;
    if (name === "key" || name === "ref" || /^on[A-Z]/.test(name) || name === "suppressHydrationWarning") return;
    if (hasJsx(value)) needsReact(a, "JSX in an attribute");
    const literal = t.isStringLiteral(value) ? value.value : t.isNumericLiteral(value) ? "" + value.value : undefined;
    if (name === "style") return this.attribute(call("style", value));
    if (flags.has(name)) return this.attribute(call("flag", text(` ${name}=""`), value));
    if (name === "href" && tag === "a") return literal !== undefined && !literal.includes(":") ? this.known(` href="${escape(literal)}"`, false) : this.attribute(call("url", text(' href="'), value, t.booleanLiteral(true)));
    if (name === "src" && tag === "img") {
      if (!lazyImages.has(a.loc?.start.index) && names.some((n) => ["srcSet", "fetchPriority", "sizes", "crossOrigin", "referrerPolicy"].includes(n))) needsReact(a, "an image with more than a src, which React preloads in its own way");
      return this.attribute(call(lazyImages.has(a.loc?.start.index) ? "url" : "image", text(' src="'), value));
    }
    if (/^(data|aria)-[a-z-]+$/.test(name) || withBooleans.has(name)) return literal !== undefined ? this.known(` ${name}="${escape(literal)}"`, false) : this.attribute(call("attributeWithBooleans", text(` ${name}="`), value));
    if (!plain.has(html)) needsReact(a, `the attribute ${name}`);
    return literal !== undefined ? this.known(` ${html}="${escape(literal)}"`, false) : this.attribute(call("attribute", text(` ${html}="`), value));
  }
}
const valueOf = (a) => (a.value === null ? t.booleanLiteral(true) : t.isJSXExpressionContainer(a.value) ? a.value.expression : a.value);
const hasJsx = (node) => { let found = false; t.traverseFast(node, (n) => { found ||= t.isJSXElement(n) || t.isJSXFragment(n); }); return found; };

/** A function body whose returns write what they return. */
class Returns {
  constructor(body) { this.body = body; this.statement(body); }
  statement(node) {
    if (t.isBlockStatement(node)) node.body = node.body.flatMap((s) => this.statement(s));
    else if (t.isReturnStatement(node)) { const w = new Writer(undefined); if (node.argument) w.child(node.argument); return [...w.block().body, t.returnStatement()]; }
    else if (t.isIfStatement(node)) { node.consequent = t.blockStatement([this.statement(node.consequent)].flat()); if (node.alternate) node.alternate = t.blockStatement([this.statement(node.alternate)].flat()); }
    else if (hasJsx(node)) needsReact(node, `JSX inside of ${node.type}`);
    else if (returnsInside(node)) needsReact(node, `a return inside of ${node.type}`);
    return node;
  }
}
const returnsInside = (node) => { let found = false; const go = (n) => { if (!n || typeof n !== "object" || t.isFunction(n)) return; if (t.isReturnStatement(n)) found = true; for (const k of t.VISITOR_KEYS[n.type] ?? []) for (const c of [n[k]].flat()) go(c); }; go(node); return found; };

/** `React.useState` and the like, written as `useState`. Returns the names that the module has to import for that. */
const withoutNamespace = (program) => {
  const names = new Set();
  for (const s of program.get("body")) if (s.isImportDeclaration() && s.node.source.value === "react") for (const x of s.get("specifiers")) {
    if (x.isImportSpecifier()) continue;
    for (const use of program.scope.getBinding(x.node.local.name)?.referencePaths ?? []) {
      const p = use.parentPath;
      if (p.isMemberExpression({ computed: false }) && fromReact.has(p.node.property.name) && !p.scope.hasBinding(p.node.property.name)) { names.add(p.node.property.name); p.replaceWith(t.identifier(p.node.property.name)); }
      else if (p.isJSXMemberExpression() && p.node.property.name === "Fragment") { const e = p.findParent((q) => q.isJSXElement()); if (e && !p.parentPath.isJSXClosingElement() && e.node.openingElement.attributes.every((a) => a.name?.name === "key")) e.replaceWith(t.jsxFragment(t.jsxOpeningFragment(), t.jsxClosingFragment(), e.node.children)); }
    }
  }
  return [...names];
};

/** What a component may not do, for it runs once here and React could run it again or keep what it does. */
const checkBody = (path) => {
  const states = new Set();
  path.traverse({
    VariableDeclarator(p) { if (t.isCallExpression(p.node.init) && /^use(State|Reducer|Transition)$/.test(p.node.init.callee.name ?? "") && t.isArrayPattern(p.node.id) && t.isIdentifier(p.node.id.elements[1])) states.add(p.node.id.elements[1].name); },
    CallExpression(p) {
      const name = p.node.callee.name;
      if (/^use[A-Z]/.test(name ?? "") && !hooks.has(name)) needsReact(p.node, `the hook ${name}`);
      if (/^use[A-Z]/.test(name ?? "") && p.getFunctionParent().node !== path.node) needsReact(p.node, `${name} inside of another function`);
      if (states.has(name) && p.getFunctionParent().node === path.node) needsReact(p.node, `${name} is called while the component renders`);
    },
    ThisExpression(p) { if (p.getFunctionParent()?.node === path.node) needsReact(p.node, "`this`"); },
  });
};

/** The components of a module: its functions with a name that begins with a capital letter. */
const componentsOf = (program) => program.get("body").flatMap((s) => (s.isExportNamedDeclaration() || s.isExportDefaultDeclaration() ? [s.get("declaration")] : [s])).flatMap((d) =>
  d.isFunctionDeclaration() ? [[d.node.id?.name, d]] : d.isVariableDeclaration() ? d.get("declarations").filter((v) => v.get("init").isArrowFunctionExpression()).map((v) => [v.node.id.name, v.get("init")]) : [],
).filter(([name]) => /^[A-Z]/.test(name ?? ""));

const parserOf = (filename) => ({ plugins: ["jsx", ...(/\.tsx?$/.test(filename) ? ["typescript"] : [])] });
const helpers = ["attribute", "attributeWithBooleans", "child", "children", "each", "flag", "image", "provide", "put", "style", "text", "url"];
const importOf = (names, from) => `import { ${names.map((n) => `${n} as $${n}`).join(", ")} } from "${from}";\n`;
const lazyImages = new Set(); // (by their place, for a copy of the tree has other nodes)
const markLazyImages = (program) => program.traverse({ JSXOpeningElement(p) { if (p.node.attributes.some((a) => a.name?.name === "loading" && a.value?.value === "lazy")) for (const a of p.node.attributes) lazyImages.add(a.loc?.start.index); } });
const compileFunction = (path, node) => {
  checkBody(path);
  if (!t.isBlockStatement(node.body)) node.body = t.blockStatement([t.returnStatement(node.body)]);
  new Returns(node.body);
  return node;
};

/** The module with its components as functions that write HTML. `reasons` has null for each of them, or why it needs React. `others` says of a component from elsewhere whether it's compiled. */
export function compilePage(source, filename = "page.jsx", others = () => false, withReact = false) {
  const reasons = {}, uses = {};
  // A component that uses another one that can't be compiled can't be compiled either, so this goes round until nothing changes.
  for (;;) {
    let changed = false;
    const plugin = () => ({ visitor: { Program(program) {
      const more = withoutNamespace(program);
      if (more.length > 0) program.unshiftContainer("body", t.importDeclaration(more.map((n) => t.importSpecifier(t.identifier(n), t.identifier(n))), t.stringLiteral("react")));
      program.scope.crawl();
      lazyImages.clear();
      markLazyImages(program);
      const all = componentsOf(program), own = new Set(all.map(([name]) => name));
      for (const [name] of all) reasons[name] ??= null;
      Writer.withReact = withReact;
      Writer.isCompiled = (name) => (own.has(name) ? reasons[name] === null : others(name));
      // Types are gone when this runs. Anything else of React that isn't in the runtime keeps those on React that use it.
      for (const s of program.get("body")) if (s.isImportDeclaration() && s.node.importKind !== "type" && s.node.source.value === "react") for (const x of s.get("specifiers")) {
        if (x.node.importKind === "type" || (x.isImportSpecifier() && fromReact.has(x.node.imported.name))) continue;
        for (const use of program.scope.getBinding(x.node.local.name)?.referencePaths ?? []) {
          const user = all.find(([, path]) => use.findParent((p) => p.node === path.node));
          const what = use.parentPath.isMemberExpression() || use.parentPath.isJSXMemberExpression() ? "React." + use.parent.property.name : x.node.local.name;
          if (user && !use.findParent((p) => p.isTSType()) && reasons[user[0]] === null) { reasons[user[0]] = `${what} of react`; changed = true; }
        }
      }
      for (const [name, path] of all) {
        if (reasons[name] !== null) continue;
        Writer.uses = uses[name] = new Set();
        try { compileFunction(path, path.node); } catch (e) { if (!(e instanceof NeedsReact)) throw e; reasons[name] = e.message; changed = true; }
      }
    } } });
    const { code } = transformSync(source, { babelrc: false, configFile: false, filename, parserOpts: parserOf(filename), plugins: [plugin] });
    if (!changed) return { code: importOf(helpers, "./runtime.js") + code.replace(/from "react";/g, 'from "./runtime.js";'), reasons, uses };
  }
}

/**
 * The module as it is, where the inside of an element is a text wherever all of it can be compiled: `<li className="card">…</li>` becomes
 * `<$Inside tag="li" props={{ className: "card" }} write={() => {…}} original={() => <>…</>} />`. That is a component, for the text has to be made when React gets there: only then the contexts have their values.
 * A component that can be compiled as a whole also gets `Card.$html`, which writes it into the text of another element. `elements` counts the JSX elements, and those that are in such texts.
 */
export function compileInsides(source, filename = "page.jsx", others = () => false) {
  const { reasons } = compilePage(source, filename, others, true), elements = { all: 0, compiled: 0 };
  const plugin = () => ({ visitor: { Program(program) {
    withoutNamespace(program);
    program.scope.crawl();
    lazyImages.clear();
    markLazyImages(program);
    Object.assign(Writer, { withReact: true, uses: new Set(), isCompiled: (name) => (name in reasons ? reasons[name] === null : others(name)) });
    const writers = componentsOf(program).filter(([name]) => reasons[name] === null).map(([name, path]) => {
      const { id, params, body } = compileFunction(path, t.cloneNode(path.node, true, false));
      return [path.find((p) => p.parentPath.isProgram()), t.expressionStatement(t.assignmentExpression("=", t.memberExpression(t.identifier(name), t.identifier("$html")), t.functionExpression(id, params, body)))];
    });
    // The text is made when React gets to it, and that's later than the line of the JSX. So nothing in it may change after that line: no variable that is set again,
    // and nothing that the component itself can change, which are its own lists and objects that it calls something on or sets something in.
    const changesLater = (p) => {
      let found = null;
      const body = p.getFunctionParent();
      p.traverse({ ReferencedIdentifier(use) {
        const binding = use.scope.getBinding(use.node.name);
        if (!binding || binding.scope.path.isProgram() && binding.constant || p.node.start <= binding.identifier.start && binding.identifier.end <= p.node.end) return;
        if (!binding.constant) found ??= `${use.node.name} is set more than once`;
        const own = binding.path.isVariableDeclarator() && binding.scope.getFunctionParent() === body?.scope;
        if (own && !isReturned(p)) for (const other of binding.referencePaths) if (other.node.start > p.node.end && !other.parentPath.isJSXExpressionContainer()) found ??= `${use.node.name} is used after this`;
      } });
      return found;
    };
    const isReturned = (p) => { const s = p.getStatementParent(); return s?.isReturnStatement() && s.getFunctionParent() === p.getFunctionParent(); };
    const count = (node) => { let n = 0; t.traverseFast(node, (x) => { n += t.isJSXElement(x) ? 1 : 0; }); return n; };
    const attribute = (name, value) => t.jsxAttribute(t.jsxIdentifier(name), t.jsxExpressionContainer(value));
    program.traverse({ JSXElement(p) {
      const { node } = p, { name, attributes } = node.openingElement, around = p.parentPath.isJSXElement() && p.parent.openingElement.name;
      elements.all++;
      if (!t.isJSXIdentifier(name) || !elementsWithoutRules.has(name.name) || selfClosing.has(name.name) || attributes.some((a) => t.isJSXNamespacedName(a.name) || a.name?.name === "dangerouslySetInnerHTML")) return;
      // A component that React runs can look at the elements that it gets, so these stay what they are. What is in them can still be a text.
      if (around && !(t.isJSXIdentifier(around) && /^[a-z]/.test(around.name)) && !(t.isJSXMemberExpression(around) && around.property.name === "Provider")) return;
      if (!node.children.some((c) => hasJsx(c)) || changesLater(p) !== null) return;
      const writer = new Writer(false);
      try { writer.children(node.children.map((c) => t.cloneNode(c, true))); } catch (e) { if (e instanceof NeedsReact) return; throw e; }
      const original = t.jsxFragment(t.jsxOpeningFragment(), t.jsxClosingFragment(), node.children), inside = count(original);
      elements.all += inside;
      elements.compiled += inside;
      const key = attributes.filter((a) => a.name?.name === "key"), props = t.objectExpression(attributes.filter((a) => !key.includes(a)).map((a) => (t.isJSXSpreadAttribute(a) ? t.spreadElement(a.argument) : t.objectProperty(text(a.name.name), valueOf(a)))));
      p.replaceWith(t.jsxElement(t.jsxOpeningElement(t.jsxIdentifier("$Inside"), [...key, attribute("tag", text(name.name)), attribute("props", props), attribute("write", t.arrowFunctionExpression([], writer.block())), attribute("original", t.arrowFunctionExpression([], original))], true), null, []));
      p.skip();
    } });
    for (const [after, statement] of writers.reverse()) after.insertAfter(statement);
  } } });
  const { code } = transformSync(source, { babelrc: false, configFile: false, filename, parserOpts: parserOf(filename), plugins: [plugin] });
  return { code: importOf(helpers.filter((n) => n !== "provide"), "./runtime.js") + importOf(["component", "Inside"], "./inside.js") + code, reasons, elements };
}
