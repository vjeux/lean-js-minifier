((reportError, __REACT_DEVTOOLS_GLOBAL_HOOK__) => {
(() => {
  // runtime.js
  var entities = { '"': "&quot;", "&": "&amp;", "'": "&#x27;", "<": "&lt;", ">": "&gt;" };
  var escape = (value) => {
    const text2 = typeof value === "string" ? value : "" + value;
    return /["'&<>]/.test(text2) ? text2.replace(/["'&<>]/g, (c) => entities[c]) : text2;
  };
  var out = "";
  var lastIsText = false;
  var images = /* @__PURE__ */ new Set();
  function render(Component, props) {
    const before = [out, lastIsText, images];
    [out, lastIsText, images] = ["", false, /* @__PURE__ */ new Set()];
    try {
      Component(props);
      return { html: out, images: [...images] };
    } finally {
      [out, lastIsText, images] = before;
    }
  }
  var put = (html, endsWithText) => {
    out += html;
    lastIsText = endsWithText;
  };
  var text = (escaped) => {
    out += lastIsText ? "<!-- -->" + escaped : escaped;
    lastIsText = true;
  };
  var Children = class {
    constructor(write) {
      this.write = write;
    }
  };
  var child = (value) => {
    if (typeof value === "string") {
      if (value !== "") text(escape(value));
    } else if (typeof value === "number" || typeof value === "bigint") text("" + value);
    else if (value == null || typeof value === "boolean") return;
    else if (value instanceof Children) value.write();
    else if (Array.isArray(value)) value.forEach(child);
    else throw Error("React has to render this child: " + Object.prototype.toString.call(value));
  };
  var attribute = (start, value) => {
    if (value != null && typeof value !== "boolean" && typeof value !== "function" && typeof value !== "symbol") out += start + escape(value) + '"';
  };
  var unitless = new Set(`
  animationIterationCount aspectRatio borderImageOutset borderImageSlice borderImageWidth boxFlex boxFlexGroup boxOrdinalGroup columnCount columns flex flexGrow
  flexPositive flexShrink flexNegative flexOrder gridArea gridRow gridRowEnd gridRowSpan gridRowStart gridColumn gridColumnEnd gridColumnSpan gridColumnStart
  fontWeight lineClamp lineHeight opacity order orphans scale tabSize widows zIndex zoom fillOpacity floodOpacity stopOpacity strokeDasharray strokeDashoffset
  strokeMiterlimit strokeOpacity strokeWidth MozAnimationIterationCount MozBoxFlex MozBoxFlexGroup MozLineClamp msAnimationIterationCount msFlex msZoom msFlexGrow
  msFlexNegative msFlexOrder msFlexPositive msFlexShrink msGridColumn msGridColumnSpan msGridRow msGridRowSpan WebkitAnimationIterationCount WebkitBoxFlex
  WebKitBoxFlexGroup WebkitBoxOrdinalGroup WebkitColumnCount WebkitColumns WebkitFlex WebkitFlexGrow WebkitFlexPositive WebkitFlexShrink WebkitLineClamp`.trim().split(/\s+/));

  // page:page
  var words = {
    en: ["Hello", "Settings"],
    de: ["Hallo", "Einstellungen"],
    fr: ["Bonjour", "R\xE9glages"]
  };
  function Page({
    language
  }) {
    const [hello, settings] = language === "de" ? words.de : language === "fr" ? words.fr : words.en;
    put("<main", false);
    attribute(' class="', language === "" ? "card unset" : "card");
    put("><h1>", false);
    child(hello);
    text(" &amp; welcome");
    put('</h1><a href="/settings">', false);
    child(settings);
    put("</a></main>", false);
    return;
  }

  // <stdin>
  print(render(Page, { language: answer() }).html);
})();
})((error) => { throw error; }, undefined);
