// A search tree with numbers in it, and what can be asked of it.
function TreeNode(key) {
  this.key = key;
  this.left = null;
  this.right = null;
}
function SearchTree() {
  this.root = null;
  this.size = 0;
}
SearchTree.prototype.insert = function (key) {
  var newNode = new TreeNode(key);
  if (this.root === null) {
    this.root = newNode;
    this.size++;
    return true;
  }
  var currentNode = this.root;
  while (true) {
    if (key === currentNode.key) return false;
    var side = key < currentNode.key ? "left" : "right";
    if (currentNode[side] === null) {
      currentNode[side] = newNode;
      this.size++;
      return true;
    }
    currentNode = currentNode[side];
  }
};
SearchTree.prototype.height = function () {
  function heightOf(node) {
    return node === null ? 0 : 1 + Math.max(heightOf(node.left), heightOf(node.right));
  }
  return heightOf(this.root);
};
SearchTree.prototype.keys = function () {
  var result = [];
  (function visit(node) {
    if (node) {
      visit(node.left);
      result.push(node.key);
      visit(node.right);
    }
  })(this.root);
  return result;
};

var searchTree = new SearchTree();
var seed = 42, rejected = 0;
for (var round = 0; round < 60; round++) {
  seed = (seed * 16807) % 2147483647;
  if (!searchTree.insert(seed % 90)) rejected++;
}
print(searchTree.keys().join(" "));
print("size " + searchTree.size + ", height " + searchTree.height() + ", " + rejected + " were there before");
