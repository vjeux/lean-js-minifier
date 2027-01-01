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
const {c: _c} = React;const {useState} = React;const {jsx: _jsx,jsxs: _jsxs} = React;function StepList(t0){const $=_c(6);const{steps,current}=t0;if($[1]===$[0]||_changed($[1],steps)||_changed($[2],current)){const items=steps.filter(step=>step.isNeeded!==false);const t1=items.map((step,i)=>_jsxs("li",{children:[i===current?_jsx("strong",{children:step.name}):step.name,i<current&&" (done)"]},step.name));$[1]=steps;$[2]=current;$[3]=t1}const t1=$[3];if($[4]===$[0]||_changed($[4],t1)){const t2=_jsx("ul",{children:t1});$[4]=t1;$[5]=t2}const t2=$[5];return t2}function TeaTimer(t0){const $=_c(15);const{title,steps}=t0;const[step,setStep]=useState(0);const last=steps.length-2;if($[1]===$[0]||_changed($[1],step)||_changed($[2],last)||_changed($[3],setStep)){const onClick=()=>setStep(step===last?0:step+1);$[1]=step;$[2]=last;$[3]=setStep;$[4]=onClick}const onClick=$[4];if($[5]===$[0]||_changed($[5],title)){const t1=_jsxs("h1",{children:[title,": "]});$[5]=title;$[6]=t1}const t1=$[6];const t2=StepList;if($[7]===$[0]||_changed($[7],steps)||_changed($[8],step)||_changed($[9],t2)){const t3=_jsx(t2,{steps,current:step});$[7]=steps;$[8]=step;$[9]=t2;$[10]=t3}const t3=$[10];if($[11]===$[0]||_changed($[11],t1)||_changed($[12],t3)||_changed($[13],onClick)){const t4=_jsxs("div",{onClick,children:[t1,t3]});$[11]=t1;$[12]=t3;$[13]=onClick;$[14]=t4}const t4=$[14];return t4}const steps=[{name:"Boil the water"},{name:"Add sugar",isNeeded:false},{name:"Steep the tea"},{name:"Enjoy"}];React.render(_jsx(TeaTimer,{title:"Tea",steps}));function _changed(a,b){return a!==b||a===0&&1/a!==1/b}
})();
