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
const {c: _c} = React;const {useState} = React;const {jsx: _jsx,jsxs: _jsxs} = React;function List(t0){const $=_c(5);const{items}=t0;if($[1]===$[0]||_changed($[1],items)){const t1=items.map(item=>_jsx("li",{children:item},item));$[1]=items;$[2]=t1}const t1=$[2];if($[3]===$[0]||_changed($[3],t1)){const t2=_jsx("ul",{children:t1});$[3]=t1;$[4]=t2}const t2=$[4];return t2}function App(t0){const $=_c(14);const{items}=t0;const[count,setCount]=useState(0);if($[1]===$[0]||_changed($[1],count)||_changed($[2],items)||_changed($[3],setCount)){const onClick=()=>{if(count<3){items.push("tea "+count);setCount(count+1)}};$[1]=count;$[2]=items;$[3]=setCount;$[4]=onClick}const onClick=$[4];const t1=List;if($[5]===$[0]||_changed($[5],items)||_changed($[6],t1)){const t2=_jsx(t1,{items});$[5]=items;$[6]=t1;$[7]=t2}const t2=$[7];if($[8]===$[0]||_changed($[8],count)){const t3=_jsx("p",{children:count});$[8]=count;$[9]=t3}const t3=$[9];if($[10]===$[0]||_changed($[10],t2)||_changed($[11],t3)||_changed($[12],onClick)){const t4=_jsxs("div",{onClick,children:[t2,t3]});$[10]=t2;$[11]=t3;$[12]=onClick;$[13]=t4}const t4=$[13];return t4}React.render(_jsx(App,{items:["water"]}));function _changed(a,b){return a!==b||a===0&&1/a!==1/b}
})();
