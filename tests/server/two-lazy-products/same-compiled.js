((reportError, __REACT_DEVTOOLS_GLOBAL_HOOK__) => {
(() => {
  // runtime.js
  var isSpecial = /["'&<>]/;
  var escape = (text2) => {
    if (typeof text2 === "boolean" || typeof text2 === "number" || typeof text2 === "bigint") return "" + text2;
    text2 = "" + text2;
    const first = isSpecial.exec(text2);
    if (first) {
      let html2 = "", index, lastIndex = 0, entity;
      for (index = first.index; index < text2.length; index++) {
        switch (text2.charCodeAt(index)) {
          case 34:
            entity = "&quot;";
            break;
          case 38:
            entity = "&amp;";
            break;
          case 39:
            entity = "&#x27;";
            break;
          case 60:
            entity = "&lt;";
            break;
          case 62:
            entity = "&gt;";
            break;
          default:
            continue;
        }
        if (lastIndex !== index) html2 += text2.slice(lastIndex, index);
        lastIndex = index + 1;
        html2 += entity;
      }
      text2 = lastIndex !== index ? html2 + text2.slice(lastIndex, index) : html2;
    }
    return text2;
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
  var put = (html2, endsWithText) => {
    out += html2;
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
  var children = (write) => new Children(write);
  var child = (value) => {
    if (typeof value === "string") {
      if (value !== "") text(escape(value));
    } else if (typeof value === "number" || typeof value === "bigint") text("" + value);
    else if (value == null || typeof value === "boolean") return;
    else if (value instanceof Children) value.write();
    else if (Array.isArray(value)) value.forEach(child);
    else throw Error("React has to render this child: " + Object.prototype.toString.call(value));
  };
  var each = (list, write) => {
    if (!Array.isArray(list)) throw Error("`map` of something that is no array");
    list.forEach(write);
  };
  var attribute = (start, value) => {
    if (value != null && typeof value !== "boolean" && typeof value !== "function" && typeof value !== "symbol") out += start + escape(value) + '"';
  };
  var attributeWithBooleans = (start, value) => {
    if (value != null && typeof value !== "function" && typeof value !== "symbol") out += start + escape(value) + '"';
  };
  var flag = (html2, value) => {
    if (value && typeof value !== "function" && typeof value !== "symbol") out += html2;
  };
  var isJavaScript = /^[\u0000-\u001F ]*j[\r\n\t]*a[\r\n\t]*v[\r\n\t]*a[\r\n\t]*s[\r\n\t]*c[\r\n\t]*r[\r\n\t]*i[\r\n\t]*p[\r\n\t]*t[\r\n\t]*:/i;
  var url = (start, value, emptyStays) => {
    if (value == null || typeof value === "boolean" || typeof value === "function" || typeof value === "symbol" || value === "" && !emptyStays) return;
    const address = "" + value;
    out += start + escape(isJavaScript.test(address) ? "javascript:throw new Error('React has blocked a javascript: URL as a security precaution.')" : address) + '"';
  };
  var unitless = new Set(`
  animationIterationCount aspectRatio borderImageOutset borderImageSlice borderImageWidth boxFlex boxFlexGroup boxOrdinalGroup columnCount columns flex flexGrow
  flexPositive flexShrink flexNegative flexOrder gridArea gridRow gridRowEnd gridRowSpan gridRowStart gridColumn gridColumnEnd gridColumnSpan gridColumnStart
  fontWeight lineClamp lineHeight opacity order orphans scale tabSize widows zIndex zoom fillOpacity floodOpacity stopOpacity strokeDasharray strokeDashoffset
  strokeMiterlimit strokeOpacity strokeWidth MozAnimationIterationCount MozBoxFlex MozBoxFlexGroup MozLineClamp msAnimationIterationCount msFlex msZoom msFlexGrow
  msFlexNegative msFlexOrder msFlexPositive msFlexShrink msGridColumn msGridColumnSpan msGridRow msGridRowSpan WebkitAnimationIterationCount WebkitBoxFlex
  WebKitBoxFlexGroup WebkitBoxOrdinalGroup WebkitColumnCount WebkitColumns WebkitFlex WebkitFlexGrow WebkitFlexPositive WebkitFlexShrink WebkitLineClamp`.trim().split(/\s+/));
  var propertyNames = /* @__PURE__ */ new Map();
  var style = (styles) => {
    let html2 = "";
    for (const key in styles) {
      const value = styles[key];
      if (!Object.hasOwn(styles, key) || value == null || typeof value === "boolean" || value === "") continue;
      let name = propertyNames.get(key);
      if (name === void 0) propertyNames.set(key, name = escape(key.startsWith("--") ? key : key.replace(/([A-Z])/g, "-$1").toLowerCase().replace(/^ms-/, "-ms-")));
      const hasUnit = typeof value === "number" && value !== 0 && !unitless.has(key) && !key.startsWith("--");
      html2 += (html2 === "" ? "" : ";") + name + ":" + (hasUnit ? value + "px" : escape(("" + value).trim()));
    }
    if (html2 !== "") out += ' style="' + html2 + '"';
  };
  var nothing = () => {
  };
  var setsState = () => {
    throw Error("a state is set while the component renders, which makes React render it again");
  };
  var createContext = (value) => ({ value });
  var provide = (context, value, write) => {
    const before = context.value;
    context.value = value;
    try {
      write();
    } finally {
      context.value = before;
    }
  };
  var useContext = (context) => context.value;
  var useState = (initial) => [typeof initial === "function" ? initial() : initial, setsState];
  var useMemo = (make) => make();
  var useCallback = (callback) => callback;
  var useRef = (current) => ({ current });
  var useEffect = nothing;

  // page:page
  var Theme = createContext("light");
  var Words = createContext({});
  var say = (words, key) => words[key] ?? key;
  function Link({
    href,
    active,
    children: children2
  }) {
    const theme = useContext(Theme);
    put("<a", false);
    url(' href="', href, true);
    attribute(' class="', "link " + theme + (active ? " active" : ""));
    attributeWithBooleans(' aria-current="', active ? "page" : void 0);
    put(">", false);
    child(children2);
    put("</a>", false);
    return;
  }
  function Button({
    kind = "primary",
    disabled,
    onClick,
    children: children2
  }) {
    const [pressed, setPressed] = useState(false);
    const press = useCallback((event) => {
      setPressed(true);
      onClick?.(event);
    }, [onClick]);
    put('<button type="button"', false);
    attribute(' class="', `button button-${kind}`);
    flag(' disabled=""', disabled);
    attributeWithBooleans(' aria-pressed="', pressed);
    put(">", false);
    child(children2);
    put("</button>", false);
    return;
  }
  var Stars = ({
    value
  }) => {
    put('<span class="stars"', false);
    attribute(' title="', value + " of 5");
    put(">", false);
    each([1, 2, 3, 4, 5], (n) => {
      put("<span", false);
      attribute(' class="', n <= value ? "star full" : "star");
      put(' aria-hidden="true">\u2605</span>', false);
    });
    put("</span>", false);
    return;
  };
  function Price({
    cents,
    was
  }) {
    const words = useContext(Words);
    const text2 = useMemo(() => "$" + (cents / 100).toFixed(2), [cents]);
    put('<p class="price">', false);
    child(text2);
    if (was) {
      put("<s>$", true);
      child((was / 100).toFixed(2));
      put("</s> <em>", false);
      child(say(words, "sale"));
      put("</em>", false);
    } else {
    }
    put("</p>", false);
    return;
  }
  function Card({
    product
  }) {
    const [open, setOpen] = useState(false);
    const title = useRef(null);
    const words = useContext(Words);
    useEffect(() => {
      if (open) title.current.focus();
    }, [open]);
    put('<li class="card"', false);
    attribute(' id="', "p" + product.id);
    attributeWithBooleans(' data-stock="', product.stock);
    put(">", false);
    Link({
      "href": "/products/" + product.slug,
      "children": children(() => {
        put('<img loading="lazy"', false);
        url(' src="', product.image);
        attribute(' alt="', product.name);
        put(' width="320" height="240"', false);
        style({
          borderRadius: 8,
          objectFit: "cover",
          opacity: product.stock ? 1 : 0.5
        });
        put("/>", false);
      })
    });
    put("<h3", false);
    attribute(' tabindex="', -1);
    put(">", false);
    child(product.name);
    put("</h3>", false);
    Stars({
      "value": product.rating
    });
    text(" ");
    put("<small>(", true);
    child(product.reviews);
    text(" ");
    child(say(words, "reviews"));
    text(")");
    put("</small>", false);
    Price({
      "cents": product.cents,
      "was": product.was
    });
    {
      const $left = product.tags.length > 0;
      if ($left) {
        put('<ul class="tags">', false);
        each(product.tags, (tag) => {
          put("<li>", false);
          child(tag);
          put("</li>", false);
        });
        put("</ul>", false);
      } else {
        child($left);
      }
    }
    if (open) {
      put("<p>", false);
      child(product.text);
      put("</p>", false);
    } else {
      put('<p class="short">', false);
      child(product.text.slice(0, 60));
      text("\u2026");
      put("</p>", false);
    }
    Button({
      "disabled": !product.stock,
      "onClick": () => setOpen(!open),
      "children": product.stock ? say(words, "buy") : say(words, "sold out")
    });
    put("</li>", false);
    return;
  }
  function Nav({
    items,
    here
  }) {
    put('<nav aria-label="Main"><ul>', false);
    each(items, (item) => {
      put("<li>", false);
      Link({
        "href": item.href,
        "active": item.href === here,
        "children": item.label
      });
      put("</li>", false);
    });
    put("</ul></nav>", false);
    return;
  }
  function Footer({
    columns
  }) {
    put("<footer>", false);
    each(columns, (column) => {
      put("<section><h4>", false);
      child(column.title);
      put("</h4><ul>", false);
      each(column.links, (link) => {
        put("<li>", false);
        Link({
          "href": link.href,
          "children": link.label
        });
        put("</li>", false);
      });
      put("</ul></section>", false);
    });
    put("<p>\xA9 <!-- -->2027<!-- --> Shop</p></footer>", false);
    return;
  }
  function Layout({
    nav,
    here,
    columns,
    children: children2
  }) {
    put('<div class="layout"><header><h1>Shop</h1>', false);
    Nav({
      "items": nav,
      "here": here
    });
    put("</header><main>", false);
    child(children2);
    put("</main>", false);
    Footer({
      "columns": columns
    });
    put("</div>", false);
    return;
  }
  function Page({
    data
  }) {
    const shown = useMemo(() => data.products.filter((product) => product.cents > 0), [data]);
    provide(Theme, data.theme, () => {
      provide(Words, data.words, () => {
        Layout({
          "nav": data.nav,
          "here": data.here,
          "columns": data.columns,
          "children": children(() => {
            put("<h2>", false);
            child(data.title);
            put("</h2><p>", false);
            child(shown.length);
            text(" products, page ");
            child(data.page);
            text(" of ");
            child(data.pages);
            put('</p><ul class="grid">', false);
            each(shown, (product) => {
              Card({
                "product": product
              });
            });
            put("</ul>", false);
          })
        });
      });
    });
    return;
  }

  // <stdin>
  var { html, images: images2 } = render(Page, { data: { "theme": "dark", "words": { "reviews": "reviews", "buy": "Add to cart", "sale": "Sale" }, "here": "/c/3", "title": "Products & more", "page": 2, "pages": 9, "nav": [{ "href": "/c/0", "label": "" }, { "href": "/c/1", "label": '"soft"' }, { "href": "/c/2", "label": "light" }, { "href": "/c/3", "label": "blue <b>" }, { "href": "/c/4", "label": "light" }, { "href": "/c/5", "label": "warm & dry" }, { "href": "/c/6", "label": "light" }, { "href": "/c/7", "label": "" }], "columns": [{ "title": "cotton wool0", "links": [{ "href": "/f/0/0", "label": "cotton " }, { "href": "/f/0/1", "label": "warm & dry wool" }, { "href": "/f/0/2", "label": "warm & dry wool" }, { "href": "/f/0/3", "label": "it's light" }, { "href": "/f/0/4", "label": "red new" }, { "href": "/f/0/5", "label": "warm & dry wool" }] }, { "title": '"soft" warm & dry1', "links": [{ "href": "/f/1/0", "label": "blue <b> new" }, { "href": "/f/1/1", "label": "warm & dry light" }, { "href": "/f/1/2", "label": "warm & dry light" }, { "href": "/f/1/3", "label": "it's warm & dry" }, { "href": "/f/1/4", "label": "it's " }, { "href": "/f/1/5", "label": "wool cotton" }] }, { "title": "it's cotton2", "links": [{ "href": "/f/2/0", "label": "blue <b> warm & dry" }, { "href": "/f/2/1", "label": 'warm & dry "soft"' }, { "href": "/f/2/2", "label": "cotton it's" }, { "href": "/f/2/3", "label": " light" }, { "href": "/f/2/4", "label": "blue <b> " }, { "href": "/f/2/5", "label": "red cotton" }] }, { "title": "warm & dry warm & dry3", "links": [{ "href": "/f/3/0", "label": '"soft" light' }, { "href": "/f/3/1", "label": '"soft" cotton' }, { "href": "/f/3/2", "label": " it's" }, { "href": "/f/3/3", "label": "light " }, { "href": "/f/3/4", "label": "red blue <b>" }, { "href": "/f/3/5", "label": "it's cotton" }] }], "products": [{ "id": 0, "slug": "p-0", "image": "/img/0.webp?w=320&q=75", "name": "blue <b>  red", "stock": 2, "rating": 1, "reviews": 24, "cents": 16038, "was": 31127, "tags": [], "text": `blue <b> "soft" blue <b> wool "soft" cotton  "soft" wool light  wool  it's "soft"  blue <b> "soft" light new` }, { "id": 1, "slug": "p-1", "image": "/img/1.webp?w=320&q=75", "name": "red it's red", "stock": 1, "rating": 4, "reviews": 82, "cents": 8091, "was": 31575, "tags": ["red0", "cotton1", '"soft"2'], "text": `red "soft" red cotton new it's  warm & dry blue <b> new light blue <b> red  new blue <b> "soft" new it's warm & dry` }] } });
  print(images2.map((src) => '<link rel="preload" as="image" href="' + escape(src) + '"/>').join("") + html);
})();
})((error) => { throw error; }, undefined);
