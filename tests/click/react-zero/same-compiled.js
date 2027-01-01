// The same page with its components compiled by lean-react-compiler (7ca1a31).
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
const {c: _c} = React;const {useState} = React;const {jsx: _jsx} = React;function Zero(t0){const $=_c(5);const{x}=t0;if($[1]===$[0]||_changed($[1],x)){const box={x};$[1]=x;$[2]=box}const box=$[2];const t2=String(1/box.x);if($[3]===$[0]||_changed($[3],t2)){const t3=_jsx("p",{children:t2});$[3]=t2;$[4]=t3}const t3=$[4];return t3}function App(){const $=_c(4);const[x,setX]=useState(0);if($[1]===$[0]||_changed($[1],x)||_changed($[2],setX)){const t0=_jsx("div",{onClick:()=>setX(-x),children:_jsx(Zero,{x})});$[1]=x;$[2]=setX;$[3]=t0}const t0=$[3];return t0}React.render(_jsx(App,{}));function _changed(a,b){return a!==b||a===0&&1/a!==1/b}
})();
