// The same page with its components compiled by babel-plugin-react-compiler 1.0.0.
// A small React: components with state and a cache, and a tree that is shown as text in the button.
var React = (function () {
  var instances = {}, instance, index, isScheduled = false, handlers = [], empty = Symbol.for("react.memo_cache_sentinel");
  function hook(make) {
    var i = index++;
    if (i === instance.length) instance.push(make());
    return [instance[i], i, instance];
  }
  function useState(initial) {
    var pair = hook(function () { return initial; });
    return [pair[0], function (next) {
      if (Object.is(pair[2][pair[1]], next)) return;
      pair[2][pair[1]] = next;
      isScheduled = true;
    }];
  }
  function c(size) {
    return hook(function () { var cells = []; for (var i = 0; i < size; i++) cells.push(empty); return cells; })[0];
  }
  function jsx(type, props, key) { return { type: type, props: props, key: key }; }
  function toText(node, path) {
    if (node === null || node === undefined || typeof node === "boolean") return "";
    if (Array.isArray(node)) return node.map(function (child, i) { return toText(child, path + "." + i); }).join("");
    if (typeof node !== "object") return String(node);
    if (typeof node.type === "function") {
      var name = path + "/" + node.type.name;
      instance = instances[name] || (instances[name] = []);
      index = 0;
      return toText(node.type(node.props), name);
    }
    if (node.props.onClick) handlers.push(node.props.onClick);
    var text = toText(node.props.children, path);
    return node.type === "strong" ? "*" + text + "*" : node.type === "li" ? "- " + text + " " : text;
  }
  function render(element) {
    var button = document.getElementById("button");
    function update() { isScheduled = false; handlers = []; button.textContent = toText(element, "root"); }
    button.addEventListener("click", function () {
      handlers.forEach(function (handler) { handler(); });
      if (isScheduled) update();
    });
    update();
  }
  return { useState: useState, c: c, jsx: jsx, jsxs: jsx, render: render };
})();
(function () {
"use strict";
const { c: _c } = React;
const { useState } = React;
const { jsx: _jsx } = React;
function Zero(t0) {
  const $ = _c(4);
  const {
    x
  } = t0;
  let t1;
  if ($[0] !== x) {
    t1 = {
      x
    };
    $[0] = x;
    $[1] = t1;
  } else {
    t1 = $[1];
  }
  const box = t1;
  const t2 = String(1 / box.x);
  let t3;
  if ($[2] !== t2) {
    t3 = /*#__PURE__*/_jsx("p", {
      children: t2
    });
    $[2] = t2;
    $[3] = t3;
  } else {
    t3 = $[3];
  }
  return t3;
}
function App() {
  const $ = _c(2);
  const [x, setX] = useState(0);
  let t0;
  if ($[0] !== x) {
    t0 = /*#__PURE__*/_jsx("div", {
      onClick: () => setX(-x),
      children: /*#__PURE__*/_jsx(Zero, {
        x: x
      })
    });
    $[0] = x;
    $[1] = t0;
  } else {
    t0 = $[1];
  }
  return t0;
}
React.render(/*#__PURE__*/_jsx(App, {}));
})();
