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
function StepList(t0) {
  const $ = _c(7);
  const {
    steps,
    current
  } = t0;
  let t1;
  if ($[0] !== current || $[1] !== steps) {
    const items = steps.filter(_temp);
    let t2;
    if ($[3] !== current) {
      t2 = (step_0, i) => /*#__PURE__*/_jsxs("li", {
        children: [i === current ? /*#__PURE__*/_jsx("strong", {
          children: step_0.name
        }) : step_0.name, i < current && " (done)"]
      }, step_0.name);
      $[3] = current;
      $[4] = t2;
    } else {
      t2 = $[4];
    }
    t1 = items.map(t2);
    $[0] = current;
    $[1] = steps;
    $[2] = t1;
  } else {
    t1 = $[2];
  }
  let t2;
  if ($[5] !== t1) {
    t2 = /*#__PURE__*/_jsx("ul", {
      children: t1
    });
    $[5] = t1;
    $[6] = t2;
  } else {
    t2 = $[6];
  }
  return t2;
}
function _temp(step) {
  return step.isNeeded !== false;
}
function TeaTimer(t0) {
  const $ = _c(12);
  const {
    title,
    steps
  } = t0;
  const [step, setStep] = useState(0);
  const last = steps.length - 2;
  let t1;
  if ($[0] !== last || $[1] !== step) {
    t1 = () => setStep(step === last ? 0 : step + 1);
    $[0] = last;
    $[1] = step;
    $[2] = t1;
  } else {
    t1 = $[2];
  }
  let t2;
  if ($[3] !== title) {
    t2 = /*#__PURE__*/_jsxs("h1", {
      children: [title, ": "]
    });
    $[3] = title;
    $[4] = t2;
  } else {
    t2 = $[4];
  }
  let t3;
  if ($[5] !== step || $[6] !== steps) {
    t3 = /*#__PURE__*/_jsx(StepList, {
      steps: steps,
      current: step
    });
    $[5] = step;
    $[6] = steps;
    $[7] = t3;
  } else {
    t3 = $[7];
  }
  let t4;
  if ($[8] !== t1 || $[9] !== t2 || $[10] !== t3) {
    t4 = /*#__PURE__*/_jsxs("div", {
      onClick: t1,
      children: [t2, t3]
    });
    $[8] = t1;
    $[9] = t2;
    $[10] = t3;
    $[11] = t4;
  } else {
    t4 = $[11];
  }
  return t4;
}
const steps = [{
  name: "Boil the water"
}, {
  name: "Add sugar",
  isNeeded: false
}, {
  name: "Steep the tea"
}, {
  name: "Enjoy"
}];
React.render(/*#__PURE__*/_jsx(TeaTimer, {
  title: "Tea",
  steps: steps
}));
})();
