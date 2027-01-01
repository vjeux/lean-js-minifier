// Names that no engine has on its built-in objects, as a library asks for them, and a method that the script adds.
function kindOf(child) {
  if (child.$$typeof) return "element " + child.type;
  if (Array.isArray(child)) return "list of " + child.length + child.type;
  return typeof child;
}
print([kindOf([1, 2]), kindOf("text"), kindOf({ $$typeof: 1, type: "b" })]);
Array.prototype.last = function () { return this[this.length - 1]; };
print([1, 2].last() + " " + Math.half + " " + new Map().first);
class Node { constructor() { this.next = null; } }
print(typeof Node + new Node().next);
