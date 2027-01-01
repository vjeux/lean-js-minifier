// A component that shows the first value of a Map. That keeps the Rules of React. React Compiler 1.0.0 remembers the iterator, and takes the next value from it in each render. All of the page is here: the app, and a small React below it.
//
//   import { useState } from "react";
//   function First({ users, title }) {
//     const [first] = users.values();
//     return <p>{title}: {first}</p>;
//   }
//   function App({ users }) {
//     const [round, setRound] = useState(1);
//     return <div onClick={() => setRound(round === 3 ? 1 : round + 1)}><First users={users} title={"Round " + round} /></div>;
//   }
//   render(<App users={new Map([[1, "Ada"], [2, "Grace"]])} />);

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
const { useState } = React;
const { jsxs: _jsxs, jsx: _jsx } = React;
function First({
  users,
  title
}) {
  const [first] = users.values();
  return /*#__PURE__*/_jsxs("p", {
    children: [title, ": ", first]
  });
}
function App({
  users
}) {
  const [round, setRound] = useState(1);
  return /*#__PURE__*/_jsx("div", {
    onClick: () => setRound(round === 3 ? 1 : round + 1),
    children: /*#__PURE__*/_jsx(First, {
      users: users,
      title: "Round " + round
    })
  });
}
React.render(/*#__PURE__*/_jsx(App, {
  users: new Map([[1, "Ada"], [2, "Grace"]])
}));
})();
