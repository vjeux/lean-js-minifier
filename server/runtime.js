// What compiled components need on a server: a text that grows, and the hooks as they are there.
// The rules come from react-dom 19.3.1, react-dom-server.node.production.js.

const isSpecial = /["'&<>]/;
/** React's own function, `escapeTextForBrowser`: both go through a text in the same steps, so that it can be proved that they write the same for every text. */
const escape = (text) => {
  if (typeof text === "boolean" || typeof text === "number" || typeof text === "bigint") return "" + text;
  text = "" + text;
  const first = isSpecial.exec(text);
  if (first) {
    let html = "", index, lastIndex = 0, entity;
    for (index = first.index; index < text.length; index++) {
      switch (text.charCodeAt(index)) {
        case 34: entity = "&quot;"; break;
        case 38: entity = "&amp;"; break;
        case 39: entity = "&#x27;"; break;
        case 60: entity = "&lt;"; break;
        case 62: entity = "&gt;"; break;
        default: continue;
      }
      if (lastIndex !== index) html += text.slice(lastIndex, index);
      lastIndex = index + 1;
      html += entity;
    }
    text = lastIndex !== index ? html + text.slice(lastIndex, index) : html;
  }
  return text;
};

let out = ""; // what is written so far
let lastIsText = false; // React puts <!-- --> between two texts that stand side by side, also when they come from two components
let images = new Set(); // what React would preload

/** Renders one component to HTML. `images` has the addresses for <link rel="preload" as="image">. */
export function render(Component, props) {
  const before = [out, lastIsText, images];
  [out, lastIsText, images] = ["", false, new Set()];
  try {
    Component(props);
    return { html: out, images: [...images] };
  } finally {
    [out, lastIsText, images] = before;
  }
}

// ## What compiled JSX calls

/** HTML that the compiler knows, and whether it ends with a text. */
export const put = (html, endsWithText) => { out += html; lastIsText = endsWithText; };

/** A text that is known and escaped already, where what stands before it isn't known. */
export const text = (escaped) => { out += lastIsText ? "<!-- -->" + escaped : escaped; lastIsText = true; };

/** JSX between the tags of a component. It is written where the component puts it. */
class Children { constructor(write) { this.write = write; } }
export const children = (write) => new Children(write);

/** Any value at the place of a child. */
export const child = (value) => {
  if (typeof value === "string") { if (value !== "") text(escape(value)); }
  else if (typeof value === "number" || typeof value === "bigint") text("" + value);
  else if (value == null || typeof value === "boolean") return;
  else if (value instanceof Children) value.write();
  else if (Array.isArray(value)) value.forEach(child);
  else throw Error("React has to render this child: " + Object.prototype.toString.call(value));
};

/** `list.map(…)` where each element is written at once. */
export const each = (list, write) => {
  if (!Array.isArray(list)) throw Error("`map` of something that is no array");
  list.forEach(write);
};

export const attribute = (start, value) => {
  if (value != null && typeof value !== "boolean" && typeof value !== "function" && typeof value !== "symbol") out += start + escape(value) + '"';
};
/** data-*, aria-* and a few more, where `true` and `false` are written, too. */
export const attributeWithBooleans = (start, value) => {
  if (value != null && typeof value !== "function" && typeof value !== "symbol") out += start + escape(value) + '"';
};
export const flag = (html, value) => { if (value && typeof value !== "function" && typeof value !== "symbol") out += html; };

const isJavaScript = /^[\u0000-\u001F ]*j[\r\n\t]*a[\r\n\t]*v[\r\n\t]*a[\r\n\t]*s[\r\n\t]*c[\r\n\t]*r[\r\n\t]*i[\r\n\t]*p[\r\n\t]*t[\r\n\t]*:/i;
/** href and src. An empty one stays only on <a>. */
export const url = (start, value, emptyStays) => {
  if (value == null || typeof value === "boolean" || typeof value === "function" || typeof value === "symbol" || (value === "" && !emptyStays)) return;
  const address = "" + value;
  out += start + escape(isJavaScript.test(address) ? "javascript:throw new Error('React has blocked a javascript: URL as a security precaution.')" : address) + '"';
};
/** The src of an image that isn't lazy: React preloads it. */
export const image = (start, value) => {
  url(start, value, false);
  if (typeof value === "string" && value !== "" && !/^data:/i.test(value)) images.add(value);
};

const unitless = new Set(`
  animationIterationCount aspectRatio borderImageOutset borderImageSlice borderImageWidth boxFlex boxFlexGroup boxOrdinalGroup columnCount columns flex flexGrow
  flexPositive flexShrink flexNegative flexOrder gridArea gridRow gridRowEnd gridRowSpan gridRowStart gridColumn gridColumnEnd gridColumnSpan gridColumnStart
  fontWeight lineClamp lineHeight opacity order orphans scale tabSize widows zIndex zoom fillOpacity floodOpacity stopOpacity strokeDasharray strokeDashoffset
  strokeMiterlimit strokeOpacity strokeWidth MozAnimationIterationCount MozBoxFlex MozBoxFlexGroup MozLineClamp msAnimationIterationCount msFlex msZoom msFlexGrow
  msFlexNegative msFlexOrder msFlexPositive msFlexShrink msGridColumn msGridColumnSpan msGridRow msGridRowSpan WebkitAnimationIterationCount WebkitBoxFlex
  WebKitBoxFlexGroup WebkitBoxOrdinalGroup WebkitColumnCount WebkitColumns WebkitFlex WebkitFlexGrow WebkitFlexPositive WebkitFlexShrink WebkitLineClamp`.trim().split(/\s+/));
const propertyNames = new Map();
export const style = (styles) => {
  let html = "";
  for (const key in styles) {
    const value = styles[key];
    if (!Object.hasOwn(styles, key) || value == null || typeof value === "boolean" || value === "") continue;
    let name = propertyNames.get(key);
    if (name === undefined) propertyNames.set(key, (name = escape(key.startsWith("--") ? key : key.replace(/([A-Z])/g, "-$1").toLowerCase().replace(/^ms-/, "-ms-"))));
    const hasUnit = typeof value === "number" && value !== 0 && !unitless.has(key) && !key.startsWith("--");
    html += (html === "" ? "" : ";") + name + ":" + (hasUnit ? value + "px" : escape(("" + value).trim()));
  }
  if (html !== "") out += ' style="' + html + '"';
};

// ## React on a server: a component runs once, so a state has its first value and effects never run

const nothing = () => {};
const setsState = () => { throw Error("a state is set while the component renders, which makes React render it again"); };
export const createContext = (value) => ({ value });
export const provide = (context, value, write) => {
  const before = context.value;
  context.value = value;
  try { write(); } finally { context.value = before; }
};
export const useContext = (context) => context.value;
export const useState = (initial) => [typeof initial === "function" ? initial() : initial, setsState];
export const useReducer = (_, initial, init) => [init ? init(initial) : initial, setsState];
export const useMemo = (make) => make();
export const useCallback = (callback) => callback;
export const useRef = (current) => ({ current });
export const useEffect = nothing, useLayoutEffect = nothing, useInsertionEffect = nothing, useImperativeHandle = nothing, useDebugValue = nothing;
export const useTransition = () => [false, setsState];
export const useDeferredValue = (value, initial) => (initial !== undefined ? initial : value);
export const useSyncExternalStore = (_subscribe, _get, getOnServer) => {
  if (getOnServer === undefined) throw Error("Missing getServerSnapshot, which is required for server-rendered content.");
  return getOnServer();
};
export const memo = (Component) => Component;
export { escape };
