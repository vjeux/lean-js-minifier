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
const { jsxs: _jsxs, jsx: _jsx } = React;
function First(t0) {
  const $ = _c(5);
  const {
    users,
    title
  } = t0;
  let t1;
  if ($[0] !== users) {
    t1 = users.values();
    $[0] = users;
    $[1] = t1;
  } else {
    t1 = $[1];
  }
  const [first] = t1;
  let t2;
  if ($[2] !== first || $[3] !== title) {
    t2 = /*#__PURE__*/_jsxs("p", {
      children: [title, ": ", first]
    });
    $[2] = first;
    $[3] = title;
    $[4] = t2;
  } else {
    t2 = $[4];
  }
  return t2;
}
function App(t0) {
  const $ = _c(8);
  const {
    users
  } = t0;
  const [round, setRound] = useState(1);
  let t1;
  if ($[0] !== round) {
    t1 = () => setRound(round === 3 ? 1 : round + 1);
    $[0] = round;
    $[1] = t1;
  } else {
    t1 = $[1];
  }
  const t2 = "Round " + round;
  let t3;
  if ($[2] !== t2 || $[3] !== users) {
    t3 = /*#__PURE__*/_jsx(First, {
      users: users,
      title: t2
    });
    $[2] = t2;
    $[3] = users;
    $[4] = t3;
  } else {
    t3 = $[4];
  }
  let t4;
  if ($[5] !== t1 || $[6] !== t3) {
    t4 = /*#__PURE__*/_jsx("div", {
      onClick: t1,
      children: t3
    });
    $[5] = t1;
    $[6] = t3;
    $[7] = t4;
  } else {
    t4 = $[7];
  }
  return t4;
}
React.render(/*#__PURE__*/_jsx(App, {
  users: new Map([[1, "Ada"], [2, "Grace"]])
}));
})();
