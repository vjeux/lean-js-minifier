// A window inherits this from EventTarget.prototype.
globalThis.addEventListener = function () { return "mine" };
print(globalThis.addEventListener());
