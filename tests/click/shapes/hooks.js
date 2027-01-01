// A small library in the way of React, and an app that uses it: components with state, and a tree that is written as text.
var TEXT_ELEMENT = "#text";

function createElement(type, props) {
  var children = [];
  for (var i = 2; i < arguments.length; i++) {
    addChild(children, arguments[i]);
  }
  return { type: type, props: Object.assign({}, props, { children: children }) };
}

function addChild(children, child) {
  if (child === null || child === undefined || child === false || child === true) return;
  if (Array.isArray(child)) {
    child.forEach(function (item) { addChild(children, item); });
  } else if (typeof child === "object") {
    children.push(child);
  } else {
    children.push({ type: TEXT_ELEMENT, props: { nodeValue: String(child), children: [] } });
  }
}

// Hooks
var currentInstance = null;
var currentHook = 0;
var isScheduled = false;

function useState(initialState) {
  var instance = currentInstance;
  var index = currentHook++;
  if (index >= instance.hooks.length) {
    instance.hooks.push(typeof initialState === "function" ? initialState() : initialState);
  }
  function setState(action) {
    var previous = instance.hooks[index];
    var next = typeof action === "function" ? action(previous) : action;
    if (!Object.is(previous, next)) {
      instance.hooks[index] = next;
      isScheduled = true;
    }
  }
  return [instance.hooks[index], setState];
}

function useReducer(reducer, initialState) {
  var pair = useState(initialState);
  return [pair[0], function dispatch(action) {
    pair[1](function (state) { return reducer(state, action); });
  }];
}

function useMemo(compute, dependencies) {
  var pair = useState(function () { return { value: compute(), dependencies: dependencies }; });
  var memo = pair[0];
  var hasChanged = dependencies.some(function (dependency, i) { return !Object.is(dependency, memo.dependencies[i]); });
  if (hasChanged) {
    memo.value = compute();
    memo.dependencies = dependencies;
  }
  return memo.value;
}

// The renderer
function createRoot(container) {
  var instances = {};
  var clickHandlers = [];

  function renderToText(element, path) {
    var type = element.type, props = element.props;
    if (type === TEXT_ELEMENT) return props.nodeValue;
    if (typeof type === "function") {
      var instance = instances[path] || (instances[path] = { hooks: [] });
      currentInstance = instance;
      currentHook = 0;
      return renderToText(type(props), path + "/" + type.displayName);
    }
    if (props.onClick) clickHandlers.push(props.onClick);
    var text = props.children.map(function (child, i) { return renderToText(child, path + "." + i); }).join("");
    return type === "strong" ? "*" + text + "*" : type === "li" ? "- " + text + " " : text;
  }

  return {
    render: function (element) {
      function update() {
        isScheduled = false;
        clickHandlers = [];
        container.textContent = renderToText(element, "root");
      }
      container.addEventListener("click", function (event) {
        clickHandlers.forEach(function (handler) { handler(event); });
        if (isScheduled) update();
      });
      update();
    }
  };
}

// The app
function stepReducer(state, action) {
  switch (action.type) {
    case "next":
      return state.step === action.last
        ? { step: 0, rounds: state.rounds + 1 }
        : { step: state.step + 1, rounds: state.rounds };
    default:
      throw new Error("Unknown action: " + action.type);
  }
}

function StepList(props) {
  var items = useMemo(function () {
    return props.steps.filter(function (step) { return step.isNeeded !== false; });
  }, [props.steps]);
  return createElement("ul", null, items.map(function (step, i) {
    var label = i === props.current ? createElement("strong", null, step.name) : step.name;
    return createElement("li", { key: step.name }, label, i < props.current && " (done)");
  }));
}
StepList.displayName = "StepList";

function TeaTimer(props) {
  var pair = useReducer(stepReducer, { step: 0, rounds: 0 });
  var state = pair[0], dispatch = pair[1];
  var last = props.steps.length - 2;
  return createElement("div", { onClick: function () { dispatch({ type: "next", last: last }); } },
    createElement("h1", null, props.title, ": "),
    createElement(StepList, { steps: props.steps, current: state.step }),
    state.rounds > 0 ? "Another cup!" : null);
}
TeaTimer.displayName = "TeaTimer";

var steps = [
  { name: "Boil the water" },
  { name: "Add sugar", isNeeded: false },
  { name: "Steep the tea" },
  { name: "Enjoy" }
];

createRoot(document.getElementById("button")).render(createElement(TeaTimer, { title: "Tea", steps: steps }));
