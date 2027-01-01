// What a library asks a browser for, and no browser has. The page knows its elements, so it knows that no element has these names.
const startButton = document.getElementById("button");
const canRunLater = typeof setImmediate === "function";
const hasTools = "__REACT_DEVTOOLS_GLOBAL_HOOK__" in globalThis;
let startCount = 0;
startButton.addEventListener("click", () => {
  startCount = (startCount + 1) % 3;
  startButton.textContent = startCount + (canRunLater || hasTools ? " later" : " now") + startButton.type$;
});
