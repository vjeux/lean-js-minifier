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
const { jsx: _jsx, jsxs: _jsxs } = React;
function List(t0) {
  const $ = _c(4);
  const {
    items
  } = t0;
  let t1;
  if ($[0] !== items) {
    t1 = items.map(_temp);
    $[0] = items;
    $[1] = t1;
  } else {
    t1 = $[1];
  }
  let t2;
  if ($[2] !== t1) {
    t2 = /*#__PURE__*/_jsx("ul", {
      children: t1
    });
    $[2] = t1;
    $[3] = t2;
  } else {
    t2 = $[3];
  }
  return t2;
}
function _temp(item) {
  return /*#__PURE__*/_jsx("li", {
    children: item
  }, item);
}
function App(t0) {
  const $ = _c(11);
  const {
    items
  } = t0;
  const [count, setCount] = useState(0);
  let t1;
  if ($[0] !== count || $[1] !== items) {
    t1 = () => {
      if (count < 3) {
        items.push("tea " + count);
        setCount(count + 1);
      }
    };
    $[0] = count;
    $[1] = items;
    $[2] = t1;
  } else {
    t1 = $[2];
  }
  let t2;
  if ($[3] !== items) {
    t2 = /*#__PURE__*/_jsx(List, {
      items: items
    });
    $[3] = items;
    $[4] = t2;
  } else {
    t2 = $[4];
  }
  let t3;
  if ($[5] !== count) {
    t3 = /*#__PURE__*/_jsx("p", {
      children: count
    });
    $[5] = count;
    $[6] = t3;
  } else {
    t3 = $[6];
  }
  let t4;
  if ($[7] !== t1 || $[8] !== t2 || $[9] !== t3) {
    t4 = /*#__PURE__*/_jsxs("div", {
      onClick: t1,
      children: [t2, t3]
    });
    $[7] = t1;
    $[8] = t2;
    $[9] = t3;
    $[10] = t4;
  } else {
    t4 = $[10];
  }
  return t4;
}
React.render(/*#__PURE__*/_jsx(App, {
  items: ["water"]
}));
})();
