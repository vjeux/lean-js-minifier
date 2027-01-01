// The same page with its components compiled by lean-react-compiler (27256b4).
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
const {c: _c} = React;const {useState} = React;const {jsxs: _jsxs,jsx: _jsx} = React;function First(t0){const $=_c(6);const{users,title}=t0;if($[1]===$[0]||_changed($[1],users)){let first;[first]=users.values();$[1]=users;$[2]=first}const first=$[2];if($[3]===$[0]||_changed($[3],title)||_changed($[4],first)){const t1=_jsxs("p",{children:[title,": ",first]});$[3]=title;$[4]=first;$[5]=t1}const t1=$[5];return t1}function App(t0){const $=_c(11);const{users}=t0;const[round,setRound]=useState(1);if($[1]===$[0]||_changed($[1],round)||_changed($[2],setRound)){const onClick=()=>setRound(round===3?1:round+1);$[1]=round;$[2]=setRound;$[3]=onClick}const onClick=$[3];const t1=First;const t2="Round "+round;if($[4]===$[0]||_changed($[4],users)||_changed($[5],t2)||_changed($[6],t1)){const t3=_jsx(t1,{users,title:t2});$[4]=users;$[5]=t2;$[6]=t1;$[7]=t3}const t3=$[7];if($[8]===$[0]||_changed($[8],onClick)||_changed($[9],t3)){const t4=_jsx("div",{onClick,children:t3});$[8]=onClick;$[9]=t3;$[10]=t4}const t4=$[10];return t4}React.render(_jsx(App,{users:new Map([[1,"Ada"],[2,"Grace"]])}));function _changed(a,b){return a!==b||a===0&&1/a!==1/b}
})();
