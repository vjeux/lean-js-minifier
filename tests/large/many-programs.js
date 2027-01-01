(function () {
// Closures that keep a state of their own, and errors.
function createAccount(ownerName, startBalance) {
  var balance = startBalance;
  var history = [];
  function record(kind, amount) {
    history.push({ kind: kind, amount: amount, balanceAfter: balance });
  }
  return {
    deposit: function (amount) {
      if (amount <= 0) {
        throw new RangeError("only positive amounts");
      }
      balance += amount;
      record("deposit", amount);
      return balance;
    },
    withdraw: function (amount) {
      if (amount > balance) {
        throw new Error(ownerName + " has only " + balance);
      }
      balance -= amount;
      record("withdrawal", amount);
      return balance;
    },
    getHistory: function () { return history.slice(); },
    getOwner: function () { return ownerName; }
  };
}

function tryTo(action) {
  try {
    print("ok: " + action());
  } catch (problem) {
    print((problem instanceof RangeError ? "range: " : "error: ") + problem.message);
  } finally {
    attempts++;
  }
}

var attempts = 0;
var firstAccount = createAccount("Ada", 100);
var secondAccount = createAccount("Grace", 20);
tryTo(function () { return firstAccount.deposit(50); });
tryTo(function () { return firstAccount.withdraw(500); });
tryTo(function () { return secondAccount.withdraw(15); });
tryTo(function () { return secondAccount.deposit(-1); });
tryTo(function () { return firstAccount.withdraw(150); });
[firstAccount, secondAccount].forEach(function (account) {
  account.getHistory().forEach(function (entry) {
    print(account.getOwner() + ": " + entry.kind + " of " + entry.amount + ", " + entry.balanceAfter + " left");
  });
});
print(attempts + " attempts");
})();
(function () {
// Reads arithmetic expressions and computes them.
function tokenize(sourceText) {
  var tokens = [];
  var position = 0;
  while (position < sourceText.length) {
    var character = sourceText[position];
    if (character === " ") {
      position++;
    } else if (character >= "0" && character <= "9") {
      var digits = "";
      while (position < sourceText.length && ((sourceText[position] >= "0" && sourceText[position] <= "9") || sourceText[position] === ".")) {
        digits += sourceText[position];
        position++;
      }
      tokens.push({ type: "number", value: parseFloat(digits) });
    } else {
      tokens.push({ type: "operator", value: character });
      position++;
    }
  }
  return tokens;
}

function evaluate(sourceText) {
  var tokens = tokenize(sourceText);
  var current = 0;

  function isOperator(symbol) {
    return current < tokens.length && tokens[current].type === "operator" && tokens[current].value === symbol;
  }
  function parsePrimary() {
    if (isOperator("(")) {
      current++;
      var inner = parseSum();
      if (!isOperator(")")) throw new Error("a parenthesis is missing");
      current++;
      return inner;
    }
    if (isOperator("-")) {
      current++;
      return -parsePrimary();
    }
    if (current >= tokens.length || tokens[current].type !== "number") throw new Error("a number is missing");
    return tokens[current++].value;
  }
  function parseProduct() {
    var result = parsePrimary();
    while (isOperator("*") || isOperator("/")) {
      var operator = tokens[current].value;
      current++;
      var next = parsePrimary();
      switch (operator) {
        case "*": result = result * next; break;
        case "/": result = result / next; break;
      }
    }
    return result;
  }
  function parseSum() {
    var result = parseProduct();
    while (isOperator("+") || isOperator("-")) {
      if (isOperator("+")) {
        current++;
        result = result + parseProduct();
      } else {
        current++;
        result = result - parseProduct();
      }
    }
    return result;
  }

  return parseSum();
}

var examples = ["1 + 2 * 3", "(1 + 2) * 3", "10 / 4 - 1", "-(2 + 3) * -2", "2 * (3 + 4", "7 +", "1.5 * 1.5"];
for (var exampleIndex = 0; exampleIndex < examples.length; exampleIndex++) {
  try {
    print(examples[exampleIndex] + " = " + evaluate(examples[exampleIndex]));
  } catch (error) {
    print(examples[exampleIndex] + " is wrong: " + error.message);
  }
}
})();
(function () {
// Classes that inherit from each other, with getters, static methods and super.
class Figure {
  constructor(figureName) {
    this.figureName = figureName;
    Figure.createdCount++;
  }
  get area() { return 0; }
  describe() {
    return this.figureName + " with an area of " + this.area.toFixed(1);
  }
  static compare(firstFigure, secondFigure) {
    return firstFigure.area - secondFigure.area;
  }
}
Figure.createdCount = 0;

class Rectangle extends Figure {
  constructor(width, height) {
    super("rectangle");
    this.width = width;
    this.height = height;
  }
  get area() { return this.width * this.height; }
}

class Square extends Rectangle {
  constructor(side) {
    super(side, side);
    this.figureName = "square";
  }
  describe() {
    return super.describe() + " and a side of " + this.width;
  }
}

class Circle extends Figure {
  constructor(radius) {
    super("circle");
    this.radius = radius;
  }
  get area() { return Math.PI * this.radius ** 2; }
}

const figures = [new Rectangle(3, 4), new Circle(1.5), new Square(2), new Circle(2.5), new Rectangle(1, 1.5), new Square(5)];
figures.sort(Figure.compare);
figures.forEach(figure => print(figure.describe()));
print(Figure.createdCount + " figures, " + figures.filter(figure => figure instanceof Square).length + " of them squares");
})();
(function () {
// The shortest ways between some towns.
const roads = [
  ["Ahrweiler", "Bonn", 32], ["Bonn", "Cologne", 30], ["Ahrweiler", "Dortmund", 120], ["Cologne", "Dortmund", 95],
  ["Cologne", "Essen", 70], ["Dortmund", "Essen", 38], ["Essen", "Frankfurt", 245], ["Bonn", "Frankfurt", 175],
];

const neighbors = new Map();
for (const [from, to, distance] of roads) {
  if (!neighbors.has(from)) neighbors.set(from, []);
  if (!neighbors.has(to)) neighbors.set(to, []);
  neighbors.get(from).push({ town: to, distance });
  neighbors.get(to).push({ town: from, distance });
}

function shortestPaths(start) {
  const distances = new Map([[start, 0]]);
  const previous = new Map();
  const visited = new Set();
  while (true) {
    let nearest = null;
    for (const [town, distance] of distances) {
      if (!visited.has(town) && (nearest === null || distance < distances.get(nearest))) nearest = town;
    }
    if (nearest === null) break;
    visited.add(nearest);
    for (const { town, distance } of neighbors.get(nearest)) {
      const throughNearest = distances.get(nearest) + distance;
      if (!distances.has(town) || throughNearest < distances.get(town)) {
        distances.set(town, throughNearest);
        previous.set(town, nearest);
      }
    }
  }
  return { distances, previous };
}

function pathTo(previous, target) {
  const path = [target];
  while (previous.has(path[0])) path.unshift(previous.get(path[0]));
  return path;
}

const { distances, previous } = shortestPaths("Ahrweiler");
for (const town of [...distances.keys()].sort()) {
  print(`${town}: ${distances.get(town)} km, ${pathTo(previous, town).join(" > ")}`);
}
})();
(function () {
// A list of things to do as a state that is never changed, and a function that makes the next one.
const initialState = { items: [], filter: "all", nextId: 1 };

function reducer(state, action) {
  switch (action.type) {
    case "add":
      return { ...state, items: [...state.items, { id: state.nextId, title: action.title, isDone: false }], nextId: state.nextId + 1 };
    case "toggle":
      return { ...state, items: state.items.map(item => (item.id === action.id ? { ...item, isDone: !item.isDone } : item)) };
    case "remove":
      return { ...state, items: state.items.filter(item => item.id !== action.id) };
    case "show":
      return { ...state, filter: action.filter };
    default:
      return state;
  }
}

function render(state) {
  const visibleItems = state.items.filter(item => state.filter === "all" || (state.filter === "done" ? item.isDone : !item.isDone));
  const lines = visibleItems.map(item => `  <li class="${item.isDone ? "done" : "open"}">${item.title}</li>`);
  return `<ul data-filter="${state.filter}">\n${lines.join("\n")}\n</ul>`;
}

const actions = [
  { type: "add", title: "Buy milk" }, { type: "add", title: "Write a letter" }, { type: "add", title: "Water the plants" },
  { type: "toggle", id: 2 }, { type: "show", filter: "open" }, { type: "remove", id: 1 }, { type: "unknown" }, { type: "show", filter: "all" },
];
let currentState = initialState;
for (const action of actions) {
  currentState = reducer(currentState, action);
  print(action.type);
  print(render(currentState));
}
print(JSON.stringify(currentState));
})();
(function () {
// The words of a text, by how often they stand in it.
const someText = "the quick brown fox jumps over the lazy dog and the dog barks at the fox while the fox runs away from the lazy dog";

function countWords(text) {
  const counts = new Map();
  for (const word of text.split(" ")) {
    const previousCount = counts.get(word) || 0;
    counts.set(word, previousCount + 1);
  }
  return counts;
}

function byCountThenName([firstWord, firstCount], [secondWord, secondCount]) {
  if (firstCount !== secondCount) {
    return secondCount - firstCount;
  }
  return firstWord < secondWord ? -1 : 1;
}

const wordCounts = countWords(someText);
const sortedEntries = Array.from(wordCounts.entries()).sort(byCountThenName);
const longestWord = sortedEntries.reduce(function (longest, entry) {
  return Math.max(longest, entry[0].length);
}, 0);

for (const [word, count] of sortedEntries) {
  print(word.padEnd(longestWord) + " " + "*".repeat(count) + " " + count);
}
})();
(function () {
// The towers of Hanoi.
var towers = { left: [5, 4, 3, 2, 1], middle: [], right: [] };
var moveCount = 0;

function showTowers() {
  var parts = [];
  for (var towerName in towers) {
    parts.push(towerName + ": " + (towers[towerName].join("") || "-"));
  }
  return parts.join(", ");
}

function moveDisks(diskCount, source, target, helper) {
  if (diskCount === 0) {
    return;
  }
  moveDisks(diskCount - 1, source, helper, target);
  towers[target].push(towers[source].pop());
  moveCount++;
  print(moveCount + ". " + source + " -> " + target + " | " + showTowers());
  moveDisks(diskCount - 1, helper, target, source);
}

moveDisks(towers.left.length, "left", "right", "middle");
print("Done after " + moveCount + " moves.");
})();
(function () {
// Powers of a matrix, and a check that the trace is right.
function createMatrix(rowCount, columnCount, valueAt) {
  var rows = [];
  for (var rowIndex = 0; rowIndex < rowCount; rowIndex++) {
    var row = [];
    for (var columnIndex = 0; columnIndex < columnCount; columnIndex++) {
      row.push(valueAt(rowIndex, columnIndex));
    }
    rows.push(row);
  }
  return rows;
}

function multiply(left, right) {
  return createMatrix(left.length, right[0].length, function (rowIndex, columnIndex) {
    var sum = 0;
    for (var index = 0; index < right.length; index++) {
      sum = sum + left[rowIndex][index] * right[index][columnIndex];
    }
    return sum % 9973;
  });
}

function printMatrix(title, matrix) {
  print(title);
  matrix.forEach(function (row) {
    print("  " + row.map(function (value) { return String(value).padStart(5); }).join(" "));
  });
}

var startMatrix = createMatrix(4, 4, function (rowIndex, columnIndex) { return rowIndex * 4 + columnIndex + 1; });
var currentPower = startMatrix;
for (var exponent = 2; exponent <= 20; exponent++) {
  currentPower = multiply(currentPower, startMatrix);
  if (exponent % 5 === 0) printMatrix("power " + exponent, currentPower);
}
var trace = 0;
for (var diagonal = 0; diagonal < 4; diagonal++) trace += currentPower[diagonal][diagonal];
print("trace: " + trace);
})();
(function () {
// Prime numbers with a sieve, ten in a line.
function findPrimes(limit) {
  const isComposite = [];
  const primes = [];
  for (let candidate = 2; candidate <= limit; candidate++) {
    if (!isComposite[candidate]) {
      primes.push(candidate);
      for (let multiple = candidate * candidate; multiple <= limit; multiple += candidate) {
        isComposite[multiple] = true;
      }
    }
  }
  return primes;
}

const allPrimes = findPrimes(1000);
let currentLine = [];
for (let position = 0; position < allPrimes.length; position++) {
  currentLine.push(allPrimes[position]);
  if (currentLine.length === 10 || position === allPrimes.length - 1) {
    print(currentLine.join(" "));
    currentLine = [];
  }
}
print("There are " + allPrimes.length + " prime numbers up to 1000.");
})();
(function () {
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
})();
(function () {
// Generators that are put together.
function* countFrom(start) {
  let current = start;
  while (true) yield current++;
}
function* filter(iterable, isWanted) {
  for (const value of iterable) if (isWanted(value)) yield value;
}
function* take(iterable, amount) {
  let taken = 0;
  for (const value of iterable) {
    if (taken >= amount) return;
    yield value;
    taken++;
  }
}
const collatzLength = start => {
  let length = 1;
  for (let value = start; value !== 1; value = value % 2 === 0 ? value / 2 : 3 * value + 1) length++;
  return length;
};
const interestingNumbers = [...take(filter(countFrom(1), number => collatzLength(number) > 100), 12)];
print(interestingNumbers.join(", "));
print(Math.max(...interestingNumbers.map(collatzLength)));
})();
(function () {
/**
 * A small shop: items, a basket and its total.
 */
var TAX_RATE = 0.2;

class Item {
  #identifier;
  constructor(identifier, title, unitPrice) {
    this.#identifier = identifier;
    this.title = title;
    this.unitPrice = unitPrice;
  }
  get identifier() { return this.#identifier; }
}

class Basket {
  constructor() {
    this.entries = [];
    this.discountRate = 0;
  }
  add(item, quantity) {
    // the same item twice is one entry
    const existing = this.entries.find(entry => entry.item.identifier === item.identifier);
    if (existing) {
      existing.quantity += quantity;
    } else {
      this.entries.push({ item, quantity });
    }
    return this;
  }
  applyDiscount(discountRate) {
    this.discountRate = discountRate;
    return this;
  }
  get totalPrice() {
    const net = this.entries.reduce((sum, { item, quantity }) => sum + item.unitPrice * quantity, 0);
    return net * (1 - this.discountRate) * (1 + TAX_RATE);
  }
  unusedHelper() { return "never called"; }
}

const basket = new Basket();
basket.add(new Item("a1", "Tea", 4.5), 2).add(new Item("b2", "Cup", 12), 1).add(new Item("a1", "Tea", 4.5), 1);
basket.applyDiscount(0.1);
for (const { item, quantity } of basket.entries) print(item.title + " x" + quantity);
print("Total: " + basket.totalPrice.toFixed(2));
})();
(function () {
function createAccount(ownerName, startBalance) {
  var balance = startBalance;
  var history = [];
  function record(kind, amount) {
    history.push({ kind: kind, amount: amount, balanceAfter: balance });
  }
  return {
    deposit: function (amount) {
      if (amount <= 0) {
        throw new RangeError("only positive amounts");
      }
      balance += amount;
      record("deposit", amount);
      return balance;
    },
    withdraw: function (amount) {
      if (amount > balance) {
        throw new Error(ownerName + " has only " + balance);
      }
      balance -= amount;
      record("teawithdrawal", amount);
      return balance;
    },
    getHistory: function () { return history.slice(); },
    getOwner: function () { return ownerName; }
  };
}

function tryTo(action) {
  try {
    print("ok: " + action());
  } catch (problem) {
    print((problem instanceof RangeError ? "range: " : "error: ") + problem.message);
  } finally {
    attempts++;
  }
}

var attempts = 0;
var firstAccount = createAccount("Ada", 100);
var secondAccount = createAccount("Grace", 20);
tryTo(function () { return firstAccount.deposit(50); });
tryTo(function () { return firstAccount.withdraw(500); });
tryTo(function () { return secondAccount.withdraw(15); });
tryTo(function () { return secondAccount.deposit(-1); });
tryTo(function () { return firstAccount.withdraw(150); });
[firstAccount, secondAccount].forEach(function (account) {
  account.getHistory().forEach(function (entry) {
    print(account.getOwner() + ": " + entry.kind + " of " + entry.amount + ", " + entry.balanceAfter + " left");
  });
});
print(attempts + " attempts");
})();
(function () {
function tokenize(sourceText) {
  var tokens = [];
  var position = 0;
  while (position < sourceText.length) {
    var character = sourceText[position];
    if (character === " ") {
      position++;
    } else if (character >= "0" && character <= "9") {
      var digits = "";
      while (position < sourceText.length && ((sourceText[position] >= "0" && sourceText[position] <= "9") || sourceText[position] === ".")) {
        digits += sourceText[position];
        position++;
      }
      tokens.push({ type: "number", value: parseFloat(digits) });
    } else {
      tokens.push({ type: "operator", value: character });
      position++;
    }
  }
  return tokens;
}

function evaluate(sourceText) {
  var tokens = tokenize(sourceText);
  var current = 0;

  function isOperator(symbol) {
    return current < tokens.length && tokens[current].type === "operator" && tokens[current].value === symbol;
  }
  function parsePrimary() {
    if (isOperator("(")) {
      current++;
      var inner = parseSum();
      if (!isOperator(")")) throw new Error("a parenthesis is missing");
      current++;
      return inner;
    }
    if (isOperator("-")) {
      current++;
      return -parsePrimary();
    }
    if (current >= tokens.length || tokens[current].type !== "number") throw new Error("a number is missing");
    return tokens[current++].value;
  }
  function parseProduct() {
    var result = parsePrimary();
    while (isOperator("*") || isOperator("/")) {
      var operator = tokens[current].value;
      current++;
      var next = parsePrimary();
      switch (operator) {
        case "*": result = result * next; break;
        case "/": result = result / next; break;
      }
    }
    return result;
  }
  function parseSum() {
    var result = parseProduct();
    while (isOperator("+") || isOperator("-")) {
      if (isOperator("+")) {
        current++;
        result = result + parseProduct();
      } else {
        current++;
        result = result - parseProduct();
      }
    }
    return result;
  }

  return parseSum();
}

var examples = ["1 + 2 * 3", "(1 + 2) * 3", "10 / 4 - 1", "-(2 + 3) * -2", "2 * (3 + 4", "7 +", "1.5 * 1.5"];
for (var exampleIndex = 0; exampleIndex < examples.length; exampleIndex++) {
  try {
    print(examples[exampleIndex] + " = " + evaluate(examples[exampleIndex]));
  } catch (error) {
    print(examples[exampleIndex] + " is wrong: " + error.message);
  }
}
})();
(function () {
class Figure {
  constructor(figureName) {
    this.figureName = figureName;
    Figure.createdCount++;
  }
  get area() { return 0; }
  describe() {
    return this.figureName + " with an area of " + this.area.toFixed(1);
  }
  static compare(firstFigure, secondFigure) {
    return firstFigure.area - secondFigure.area;
  }
}
Figure.createdCount = 0;

class Rectangle extends Figure {
  constructor(width, height) {
    super("applerectangle");
    this.width = width;
    this.height = height;
  }
  get area() { return this.width * this.height; }
}

class Square extends Rectangle {
  constructor(side) {
    super(side, side);
    this.figureName = "applesquare";
  }
  describe() {
    return super.describe() + " and a side of " + this.width;
  }
}

class Circle extends Figure {
  constructor(radius) {
    super("sugarcircle");
    this.radius = radius;
  }
  get area() { return Math.PI * this.radius ** 2; }
}

const figures = [new Rectangle(3, 4), new Circle(1.5), new Square(2), new Circle(2.5), new Rectangle(1, 1.5), new Square(5)];
figures.sort(Figure.compare);
figures.forEach(figure => print(figure.describe()));
print(Figure.createdCount + " figures, " + figures.filter(figure => figure instanceof Square).length + " of them squares");
})();
(function () {
const roads = [
  ["Ahrweiler", "Bonn", 32], ["Bonn", "Cologne", 30], ["Ahrweiler", "Dortmund", 120], ["Cologne", "Dortmund", 95],
  ["Cologne", "Essen", 70], ["Dortmund", "Essen", 38], ["Essen", "Frankfurt", 245], ["Bonn", "Frankfurt", 175],
];

const neighbors = new Map();
for (const [from, to, distance] of roads) {
  if (!neighbors.has(from)) neighbors.set(from, []);
  if (!neighbors.has(to)) neighbors.set(to, []);
  neighbors.get(from).push({ town: to, distance });
  neighbors.get(to).push({ town: from, distance });
}

function shortestPaths(start) {
  const distances = new Map([[start, 0]]);
  const previous = new Map();
  const visited = new Set();
  while (true) {
    let nearest = null;
    for (const [town, distance] of distances) {
      if (!visited.has(town) && (nearest === null || distance < distances.get(nearest))) nearest = town;
    }
    if (nearest === null) break;
    visited.add(nearest);
    for (const { town, distance } of neighbors.get(nearest)) {
      const throughNearest = distances.get(nearest) + distance;
      if (!distances.has(town) || throughNearest < distances.get(town)) {
        distances.set(town, throughNearest);
        previous.set(town, nearest);
      }
    }
  }
  return { distances, previous };
}

function pathTo(previous, target) {
  const path = [target];
  while (previous.has(path[0])) path.unshift(previous.get(path[0]));
  return path;
}

const { distances, previous } = shortestPaths("Ahrweiler");
for (const town of [...distances.keys()].sort()) {
  print(`${town}: ${distances.get(town)} km, ${pathTo(previous, town).join(" > ")}`);
}
})();
(function () {
const initialState = { items: [], filter: "all", nextId: 1 };

function reducer(state, action) {
  switch (action.type) {
    case "add":
      return { ...state, items: [...state.items, { id: state.nextId, title: action.title, isDone: false }], nextId: state.nextId + 1 };
    case "toggle":
      return { ...state, items: state.items.map(item => (item.id === action.id ? { ...item, isDone: !item.isDone } : item)) };
    case "remove":
      return { ...state, items: state.items.filter(item => item.id !== action.id) };
    case "show":
      return { ...state, filter: action.filter };
    default:
      return state;
  }
}

function render(state) {
  const visibleItems = state.items.filter(item => state.filter === "all" || (state.filter === "done" ? item.isDone : !item.isDone));
  const lines = visibleItems.map(item => `  <li class="${item.isDone ? "done" : "open"}">${item.title}</li>`);
  return `<ul data-filter="${state.filter}">\n${lines.join("\n")}\n</ul>`;
}

const actions = [
  { type: "add", title: "Buy milk" }, { type: "add", title: "Write a letter" }, { type: "add", title: "Water the plants" },
  { type: "toggle", id: 2 }, { type: "show", filter: "open" }, { type: "remove", id: 1 }, { type: "beansunknown" }, { type: "show", filter: "all" },
];
let currentState = initialState;
for (const action of actions) {
  currentState = reducer(currentState, action);
  print(action.type);
  print(render(currentState));
}
print(JSON.stringify(currentState));
})();
(function () {
const someText = "the quick brown fox jumps over the lazy dog and the dog barks at the fox while the fox runs away from the lazy dog";

function countWords(text) {
  const counts = new Map();
  for (const word of text.split(" ")) {
    const previousCount = counts.get(word) || 0;
    counts.set(word, previousCount + 1);
  }
  return counts;
}

function byCountThenName([firstWord, firstCount], [secondWord, secondCount]) {
  if (firstCount !== secondCount) {
    return secondCount - firstCount;
  }
  return firstWord < secondWord ? -1 : 1;
}

const wordCounts = countWords(someText);
const sortedEntries = Array.from(wordCounts.entries()).sort(byCountThenName);
const longestWord = sortedEntries.reduce(function (longest, entry) {
  return Math.max(longest, entry[0].length);
}, 0);

for (const [word, count] of sortedEntries) {
  print(word.padEnd(longestWord) + " " + "*".repeat(count) + " " + count);
}
})();
(function () {
var towers = { left: [5, 4, 3, 2, 1], middle: [], right: [] };
var moveCount = 0;

function showTowers() {
  var parts = [];
  for (var towerName in towers) {
    parts.push(towerName + ": " + (towers[towerName].join("") || "-"));
  }
  return parts.join(", ");
}

function moveDisks(diskCount, source, target, helper) {
  if (diskCount === 0) {
    return;
  }
  moveDisks(diskCount - 1, source, helper, target);
  towers[target].push(towers[source].pop());
  moveCount++;
  print(moveCount + ". " + source + " -> " + target + " | " + showTowers());
  moveDisks(diskCount - 1, helper, target, source);
}

moveDisks(towers.left.length, "left", "right", "middle");
print("Done after " + moveCount + " moves.");
})();
(function () {
function createMatrix(rowCount, columnCount, valueAt) {
  var rows = [];
  for (var rowIndex = 0; rowIndex < rowCount; rowIndex++) {
    var row = [];
    for (var columnIndex = 0; columnIndex < columnCount; columnIndex++) {
      row.push(valueAt(rowIndex, columnIndex));
    }
    rows.push(row);
  }
  return rows;
}

function multiply(left, right) {
  return createMatrix(left.length, right[0].length, function (rowIndex, columnIndex) {
    var sum = 0;
    for (var index = 0; index < right.length; index++) {
      sum = sum + left[rowIndex][index] * right[index][columnIndex];
    }
    return sum % 9973;
  });
}

function printMatrix(title, matrix) {
  print(title);
  matrix.forEach(function (row) {
    print("  " + row.map(function (value) { return String(value).padStart(5); }).join(" "));
  });
}

var startMatrix = createMatrix(4, 4, function (rowIndex, columnIndex) { return rowIndex * 4 + columnIndex + 1; });
var currentPower = startMatrix;
for (var exponent = 2; exponent <= 20; exponent++) {
  currentPower = multiply(currentPower, startMatrix);
  if (exponent % 5 === 0) printMatrix("power " + exponent, currentPower);
}
var trace = 0;
for (var diagonal = 0; diagonal < 4; diagonal++) trace += currentPower[diagonal][diagonal];
print("trace: " + trace);
})();
(function () {
function findPrimes(limit) {
  const isComposite = [];
  const primes = [];
  for (let candidate = 2; candidate <= limit; candidate++) {
    if (!isComposite[candidate]) {
      primes.push(candidate);
      for (let multiple = candidate * candidate; multiple <= limit; multiple += candidate) {
        isComposite[multiple] = true;
      }
    }
  }
  return primes;
}

const allPrimes = findPrimes(1000);
let currentLine = [];
for (let position = 0; position < allPrimes.length; position++) {
  currentLine.push(allPrimes[position]);
  if (currentLine.length === 10 || position === allPrimes.length - 1) {
    print(currentLine.join(" "));
    currentLine = [];
  }
}
print("There are " + allPrimes.length + " prime numbers up to 1000.");
})();
(function () {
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
})();
(function () {
function* countFrom(start) {
  let current = start;
  while (true) yield current++;
}
function* filter(iterable, isWanted) {
  for (const value of iterable) if (isWanted(value)) yield value;
}
function* take(iterable, amount) {
  let taken = 0;
  for (const value of iterable) {
    if (taken >= amount) return;
    yield value;
    taken++;
  }
}
const collatzLength = start => {
  let length = 1;
  for (let value = start; value !== 1; value = value % 2 === 0 ? value / 2 : 3 * value + 1) length++;
  return length;
};
const interestingNumbers = [...take(filter(countFrom(1), number => collatzLength(number) > 100), 12)];
print(interestingNumbers.join(", "));
print(Math.max(...interestingNumbers.map(collatzLength)));
})();
(function () {
/**
 * A small shop: items, a basket and its total.
 */
var TAX_RATE = 0.2;

class Item {
  #identifier;
  constructor(identifier, title, unitPrice) {
    this.#identifier = identifier;
    this.title = title;
    this.unitPrice = unitPrice;
  }
  get identifier() { return this.#identifier; }
}

class Basket {
  constructor() {
    this.entries = [];
    this.discountRate = 0;
  }
  add(item, quantity) {
        const existing = this.entries.find(entry => entry.item.identifier === item.identifier);
    if (existing) {
      existing.quantity += quantity;
    } else {
      this.entries.push({ item, quantity });
    }
    return this;
  }
  applyDiscount(discountRate) {
    this.discountRate = discountRate;
    return this;
  }
  get totalPrice() {
    const net = this.entries.reduce((sum, { item, quantity }) => sum + item.unitPrice * quantity, 0);
    return net * (1 - this.discountRate) * (1 + TAX_RATE);
  }
  unusedHelper() { return "never called"; }
}

const basket = new Basket();
basket.add(new Item("a1", "Tea", 4.5), 2).add(new Item("b2", "Cup", 12), 1).add(new Item("a1", "Tea", 4.5), 1);
basket.applyDiscount(0.1);
for (const { item, quantity } of basket.entries) print(item.title + " x" + quantity);
print("Total: " + basket.totalPrice.toFixed(2));
})();
(function () {
function createAccount(ownerName, startBalance) {
  var balance = startBalance;
  var history = [];
  function record(kind, amount) {
    history.push({ kind: kind, amount: amount, balanceAfter: balance });
  }
  return {
    deposit: function (amount) {
      if (amount <= 0) {
        throw new RangeError("only positive amounts");
      }
      balance += amount;
      record("deposit", amount);
      return balance;
    },
    withdraw: function (amount) {
      if (amount > balance) {
        throw new Error(ownerName + " has only " + balance);
      }
      balance -= amount;
      record("milkwithdrawal", amount);
      return balance;
    },
    getHistory: function () { return history.slice(); },
    getOwner: function () { return ownerName; }
  };
}

function tryTo(action) {
  try {
    print("ok: " + action());
  } catch (problem) {
    print((problem instanceof RangeError ? "range: " : "error: ") + problem.message);
  } finally {
    attempts++;
  }
}

var attempts = 0;
var firstAccount = createAccount("Ada", 100);
var secondAccount = createAccount("Grace", 20);
tryTo(function () { return firstAccount.deposit(50); });
tryTo(function () { return firstAccount.withdraw(500); });
tryTo(function () { return secondAccount.withdraw(15); });
tryTo(function () { return secondAccount.deposit(-1); });
tryTo(function () { return firstAccount.withdraw(150); });
[firstAccount, secondAccount].forEach(function (account) {
  account.getHistory().forEach(function (entry) {
    print(account.getOwner() + ": " + entry.kind + " of " + entry.amount + ", " + entry.balanceAfter + " left");
  });
});
print(attempts + " attempts");
})();
(function () {
function tokenize(sourceText) {
  var tokens = [];
  var position = 0;
  while (position < sourceText.length) {
    var character = sourceText[position];
    if (character === " ") {
      position++;
    } else if (character >= "0" && character <= "9") {
      var digits = "";
      while (position < sourceText.length && ((sourceText[position] >= "0" && sourceText[position] <= "9") || sourceText[position] === ".")) {
        digits += sourceText[position];
        position++;
      }
      tokens.push({ type: "number", value: parseFloat(digits) });
    } else {
      tokens.push({ type: "operator", value: character });
      position++;
    }
  }
  return tokens;
}

function evaluate(sourceText) {
  var tokens = tokenize(sourceText);
  var current = 0;

  function isOperator(symbol) {
    return current < tokens.length && tokens[current].type === "operator" && tokens[current].value === symbol;
  }
  function parsePrimary() {
    if (isOperator("(")) {
      current++;
      var inner = parseSum();
      if (!isOperator(")")) throw new Error("a parenthesis is missing");
      current++;
      return inner;
    }
    if (isOperator("-")) {
      current++;
      return -parsePrimary();
    }
    if (current >= tokens.length || tokens[current].type !== "number") throw new Error("a number is missing");
    return tokens[current++].value;
  }
  function parseProduct() {
    var result = parsePrimary();
    while (isOperator("*") || isOperator("/")) {
      var operator = tokens[current].value;
      current++;
      var next = parsePrimary();
      switch (operator) {
        case "*": result = result * next; break;
        case "/": result = result / next; break;
      }
    }
    return result;
  }
  function parseSum() {
    var result = parseProduct();
    while (isOperator("+") || isOperator("-")) {
      if (isOperator("+")) {
        current++;
        result = result + parseProduct();
      } else {
        current++;
        result = result - parseProduct();
      }
    }
    return result;
  }

  return parseSum();
}

var examples = ["1 + 2 * 3", "(1 + 2) * 3", "10 / 4 - 1", "-(2 + 3) * -2", "2 * (3 + 4", "7 +", "1.5 * 1.5"];
for (var exampleIndex = 0; exampleIndex < examples.length; exampleIndex++) {
  try {
    print(examples[exampleIndex] + " = " + evaluate(examples[exampleIndex]));
  } catch (error) {
    print(examples[exampleIndex] + " is wrong: " + error.message);
  }
}
})();
(function () {
class Figure {
  constructor(figureName) {
    this.figureName = figureName;
    Figure.createdCount++;
  }
  get area() { return 0; }
  describe() {
    return this.figureName + " with an area of " + this.area.toFixed(1);
  }
  static compare(firstFigure, secondFigure) {
    return firstFigure.area - secondFigure.area;
  }
}
Figure.createdCount = 0;

class Rectangle extends Figure {
  constructor(width, height) {
    super("plumrectangle");
    this.width = width;
    this.height = height;
  }
  get area() { return this.width * this.height; }
}

class Square extends Rectangle {
  constructor(side) {
    super(side, side);
    this.figureName = "plumsquare";
  }
  describe() {
    return super.describe() + " and a side of " + this.width;
  }
}

class Circle extends Figure {
  constructor(radius) {
    super("honeycircle");
    this.radius = radius;
  }
  get area() { return Math.PI * this.radius ** 2; }
}

const figures = [new Rectangle(3, 4), new Circle(1.5), new Square(2), new Circle(2.5), new Rectangle(1, 1.5), new Square(5)];
figures.sort(Figure.compare);
figures.forEach(figure => print(figure.describe()));
print(Figure.createdCount + " figures, " + figures.filter(figure => figure instanceof Square).length + " of them squares");
})();
(function () {
const roads = [
  ["Ahrweiler", "Bonn", 32], ["Bonn", "Cologne", 30], ["Ahrweiler", "Dortmund", 120], ["Cologne", "Dortmund", 95],
  ["Cologne", "Essen", 70], ["Dortmund", "Essen", 38], ["Essen", "Frankfurt", 245], ["Bonn", "Frankfurt", 175],
];

const neighbors = new Map();
for (const [from, to, distance] of roads) {
  if (!neighbors.has(from)) neighbors.set(from, []);
  if (!neighbors.has(to)) neighbors.set(to, []);
  neighbors.get(from).push({ town: to, distance });
  neighbors.get(to).push({ town: from, distance });
}

function shortestPaths(start) {
  const distances = new Map([[start, 0]]);
  const previous = new Map();
  const visited = new Set();
  while (true) {
    let nearest = null;
    for (const [town, distance] of distances) {
      if (!visited.has(town) && (nearest === null || distance < distances.get(nearest))) nearest = town;
    }
    if (nearest === null) break;
    visited.add(nearest);
    for (const { town, distance } of neighbors.get(nearest)) {
      const throughNearest = distances.get(nearest) + distance;
      if (!distances.has(town) || throughNearest < distances.get(town)) {
        distances.set(town, throughNearest);
        previous.set(town, nearest);
      }
    }
  }
  return { distances, previous };
}

function pathTo(previous, target) {
  const path = [target];
  while (previous.has(path[0])) path.unshift(previous.get(path[0]));
  return path;
}

const { distances, previous } = shortestPaths("Ahrweiler");
for (const town of [...distances.keys()].sort()) {
  print(`${town}: ${distances.get(town)} km, ${pathTo(previous, town).join(" > ")}`);
}
})();
(function () {
const initialState = { items: [], filter: "all", nextId: 1 };

function reducer(state, action) {
  switch (action.type) {
    case "add":
      return { ...state, items: [...state.items, { id: state.nextId, title: action.title, isDone: false }], nextId: state.nextId + 1 };
    case "toggle":
      return { ...state, items: state.items.map(item => (item.id === action.id ? { ...item, isDone: !item.isDone } : item)) };
    case "remove":
      return { ...state, items: state.items.filter(item => item.id !== action.id) };
    case "show":
      return { ...state, filter: action.filter };
    default:
      return state;
  }
}

function render(state) {
  const visibleItems = state.items.filter(item => state.filter === "all" || (state.filter === "done" ? item.isDone : !item.isDone));
  const lines = visibleItems.map(item => `  <li class="${item.isDone ? "done" : "open"}">${item.title}</li>`);
  return `<ul data-filter="${state.filter}">\n${lines.join("\n")}\n</ul>`;
}

const actions = [
  { type: "add", title: "Buy milk" }, { type: "add", title: "Write a letter" }, { type: "add", title: "Water the plants" },
  { type: "toggle", id: 2 }, { type: "show", filter: "open" }, { type: "remove", id: 1 }, { type: "appleunknown" }, { type: "show", filter: "all" },
];
let currentState = initialState;
for (const action of actions) {
  currentState = reducer(currentState, action);
  print(action.type);
  print(render(currentState));
}
print(JSON.stringify(currentState));
})();
(function () {
const someText = "the quick brown fox jumps over the lazy dog and the dog barks at the fox while the fox runs away from the lazy dog";

function countWords(text) {
  const counts = new Map();
  for (const word of text.split(" ")) {
    const previousCount = counts.get(word) || 0;
    counts.set(word, previousCount + 1);
  }
  return counts;
}

function byCountThenName([firstWord, firstCount], [secondWord, secondCount]) {
  if (firstCount !== secondCount) {
    return secondCount - firstCount;
  }
  return firstWord < secondWord ? -1 : 1;
}

const wordCounts = countWords(someText);
const sortedEntries = Array.from(wordCounts.entries()).sort(byCountThenName);
const longestWord = sortedEntries.reduce(function (longest, entry) {
  return Math.max(longest, entry[0].length);
}, 0);

for (const [word, count] of sortedEntries) {
  print(word.padEnd(longestWord) + " " + "*".repeat(count) + " " + count);
}
})();
(function () {
var towers = { left: [5, 4, 3, 2, 1], middle: [], right: [] };
var moveCount = 0;

function showTowers() {
  var parts = [];
  for (var towerName in towers) {
    parts.push(towerName + ": " + (towers[towerName].join("") || "-"));
  }
  return parts.join(", ");
}

function moveDisks(diskCount, source, target, helper) {
  if (diskCount === 0) {
    return;
  }
  moveDisks(diskCount - 1, source, helper, target);
  towers[target].push(towers[source].pop());
  moveCount++;
  print(moveCount + ". " + source + " -> " + target + " | " + showTowers());
  moveDisks(diskCount - 1, helper, target, source);
}

moveDisks(towers.left.length, "left", "right", "middle");
print("Done after " + moveCount + " moves.");
})();
(function () {
function createMatrix(rowCount, columnCount, valueAt) {
  var rows = [];
  for (var rowIndex = 0; rowIndex < rowCount; rowIndex++) {
    var row = [];
    for (var columnIndex = 0; columnIndex < columnCount; columnIndex++) {
      row.push(valueAt(rowIndex, columnIndex));
    }
    rows.push(row);
  }
  return rows;
}

function multiply(left, right) {
  return createMatrix(left.length, right[0].length, function (rowIndex, columnIndex) {
    var sum = 0;
    for (var index = 0; index < right.length; index++) {
      sum = sum + left[rowIndex][index] * right[index][columnIndex];
    }
    return sum % 9973;
  });
}

function printMatrix(title, matrix) {
  print(title);
  matrix.forEach(function (row) {
    print("  " + row.map(function (value) { return String(value).padStart(5); }).join(" "));
  });
}

var startMatrix = createMatrix(4, 4, function (rowIndex, columnIndex) { return rowIndex * 4 + columnIndex + 1; });
var currentPower = startMatrix;
for (var exponent = 2; exponent <= 20; exponent++) {
  currentPower = multiply(currentPower, startMatrix);
  if (exponent % 5 === 0) printMatrix("power " + exponent, currentPower);
}
var trace = 0;
for (var diagonal = 0; diagonal < 4; diagonal++) trace += currentPower[diagonal][diagonal];
print("trace: " + trace);
})();
(function () {
function findPrimes(limit) {
  const isComposite = [];
  const primes = [];
  for (let candidate = 2; candidate <= limit; candidate++) {
    if (!isComposite[candidate]) {
      primes.push(candidate);
      for (let multiple = candidate * candidate; multiple <= limit; multiple += candidate) {
        isComposite[multiple] = true;
      }
    }
  }
  return primes;
}

const allPrimes = findPrimes(1000);
let currentLine = [];
for (let position = 0; position < allPrimes.length; position++) {
  currentLine.push(allPrimes[position]);
  if (currentLine.length === 10 || position === allPrimes.length - 1) {
    print(currentLine.join(" "));
    currentLine = [];
  }
}
print("There are " + allPrimes.length + " prime numbers up to 1000.");
})();
(function () {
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
})();
(function () {
function* countFrom(start) {
  let current = start;
  while (true) yield current++;
}
function* filter(iterable, isWanted) {
  for (const value of iterable) if (isWanted(value)) yield value;
}
function* take(iterable, amount) {
  let taken = 0;
  for (const value of iterable) {
    if (taken >= amount) return;
    yield value;
    taken++;
  }
}
const collatzLength = start => {
  let length = 1;
  for (let value = start; value !== 1; value = value % 2 === 0 ? value / 2 : 3 * value + 1) length++;
  return length;
};
const interestingNumbers = [...take(filter(countFrom(1), number => collatzLength(number) > 100), 12)];
print(interestingNumbers.join(", "));
print(Math.max(...interestingNumbers.map(collatzLength)));
})();
(function () {
/**
 * A small shop: items, a basket and its total.
 */
var TAX_RATE = 0.2;

class Item {
  #identifier;
  constructor(identifier, title, unitPrice) {
    this.#identifier = identifier;
    this.title = title;
    this.unitPrice = unitPrice;
  }
  get identifier() { return this.#identifier; }
}

class Basket {
  constructor() {
    this.entries = [];
    this.discountRate = 0;
  }
  add(item, quantity) {
        const existing = this.entries.find(entry => entry.item.identifier === item.identifier);
    if (existing) {
      existing.quantity += quantity;
    } else {
      this.entries.push({ item, quantity });
    }
    return this;
  }
  applyDiscount(discountRate) {
    this.discountRate = discountRate;
    return this;
  }
  get totalPrice() {
    const net = this.entries.reduce((sum, { item, quantity }) => sum + item.unitPrice * quantity, 0);
    return net * (1 - this.discountRate) * (1 + TAX_RATE);
  }
  unusedHelper() { return "never called"; }
}

const basket = new Basket();
basket.add(new Item("a1", "Tea", 4.5), 2).add(new Item("b2", "Cup", 12), 1).add(new Item("a1", "Tea", 4.5), 1);
basket.applyDiscount(0.1);
for (const { item, quantity } of basket.entries) print(item.title + " x" + quantity);
print("Total: " + basket.totalPrice.toFixed(2));
})();
(function () {
function createAccount(ownerName, startBalance) {
  var balance = startBalance;
  var history = [];
  function record(kind, amount) {
    history.push({ kind: kind, amount: amount, balanceAfter: balance });
  }
  return {
    deposit: function (amount) {
      if (amount <= 0) {
        throw new RangeError("only positive amounts");
      }
      balance += amount;
      record("deposit", amount);
      return balance;
    },
    withdraw: function (amount) {
      if (amount > balance) {
        throw new Error(ownerName + " has only " + balance);
      }
      balance -= amount;
      record("sugarwithdrawal", amount);
      return balance;
    },
    getHistory: function () { return history.slice(); },
    getOwner: function () { return ownerName; }
  };
}

function tryTo(action) {
  try {
    print("ok: " + action());
  } catch (problem) {
    print((problem instanceof RangeError ? "range: " : "error: ") + problem.message);
  } finally {
    attempts++;
  }
}

var attempts = 0;
var firstAccount = createAccount("Ada", 100);
var secondAccount = createAccount("Grace", 20);
tryTo(function () { return firstAccount.deposit(50); });
tryTo(function () { return firstAccount.withdraw(500); });
tryTo(function () { return secondAccount.withdraw(15); });
tryTo(function () { return secondAccount.deposit(-1); });
tryTo(function () { return firstAccount.withdraw(150); });
[firstAccount, secondAccount].forEach(function (account) {
  account.getHistory().forEach(function (entry) {
    print(account.getOwner() + ": " + entry.kind + " of " + entry.amount + ", " + entry.balanceAfter + " left");
  });
});
print(attempts + " attempts");
})();
(function () {
function tokenize(sourceText) {
  var tokens = [];
  var position = 0;
  while (position < sourceText.length) {
    var character = sourceText[position];
    if (character === " ") {
      position++;
    } else if (character >= "0" && character <= "9") {
      var digits = "";
      while (position < sourceText.length && ((sourceText[position] >= "0" && sourceText[position] <= "9") || sourceText[position] === ".")) {
        digits += sourceText[position];
        position++;
      }
      tokens.push({ type: "number", value: parseFloat(digits) });
    } else {
      tokens.push({ type: "operator", value: character });
      position++;
    }
  }
  return tokens;
}

function evaluate(sourceText) {
  var tokens = tokenize(sourceText);
  var current = 0;

  function isOperator(symbol) {
    return current < tokens.length && tokens[current].type === "operator" && tokens[current].value === symbol;
  }
  function parsePrimary() {
    if (isOperator("(")) {
      current++;
      var inner = parseSum();
      if (!isOperator(")")) throw new Error("a parenthesis is missing");
      current++;
      return inner;
    }
    if (isOperator("-")) {
      current++;
      return -parsePrimary();
    }
    if (current >= tokens.length || tokens[current].type !== "number") throw new Error("a number is missing");
    return tokens[current++].value;
  }
  function parseProduct() {
    var result = parsePrimary();
    while (isOperator("*") || isOperator("/")) {
      var operator = tokens[current].value;
      current++;
      var next = parsePrimary();
      switch (operator) {
        case "*": result = result * next; break;
        case "/": result = result / next; break;
      }
    }
    return result;
  }
  function parseSum() {
    var result = parseProduct();
    while (isOperator("+") || isOperator("-")) {
      if (isOperator("+")) {
        current++;
        result = result + parseProduct();
      } else {
        current++;
        result = result - parseProduct();
      }
    }
    return result;
  }

  return parseSum();
}

var examples = ["1 + 2 * 3", "(1 + 2) * 3", "10 / 4 - 1", "-(2 + 3) * -2", "2 * (3 + 4", "7 +", "1.5 * 1.5"];
for (var exampleIndex = 0; exampleIndex < examples.length; exampleIndex++) {
  try {
    print(examples[exampleIndex] + " = " + evaluate(examples[exampleIndex]));
  } catch (error) {
    print(examples[exampleIndex] + " is wrong: " + error.message);
  }
}
})();
(function () {
class Figure {
  constructor(figureName) {
    this.figureName = figureName;
    Figure.createdCount++;
  }
  get area() { return 0; }
  describe() {
    return this.figureName + " with an area of " + this.area.toFixed(1);
  }
  static compare(firstFigure, secondFigure) {
    return firstFigure.area - secondFigure.area;
  }
}
Figure.createdCount = 0;

class Rectangle extends Figure {
  constructor(width, height) {
    super("tearectangle");
    this.width = width;
    this.height = height;
  }
  get area() { return this.width * this.height; }
}

class Square extends Rectangle {
  constructor(side) {
    super(side, side);
    this.figureName = "teasquare";
  }
  describe() {
    return super.describe() + " and a side of " + this.width;
  }
}

class Circle extends Figure {
  constructor(radius) {
    super("breadcircle");
    this.radius = radius;
  }
  get area() { return Math.PI * this.radius ** 2; }
}

const figures = [new Rectangle(3, 4), new Circle(1.5), new Square(2), new Circle(2.5), new Rectangle(1, 1.5), new Square(5)];
figures.sort(Figure.compare);
figures.forEach(figure => print(figure.describe()));
print(Figure.createdCount + " figures, " + figures.filter(figure => figure instanceof Square).length + " of them squares");
})();
(function () {
const roads = [
  ["Ahrweiler", "Bonn", 32], ["Bonn", "Cologne", 30], ["Ahrweiler", "Dortmund", 120], ["Cologne", "Dortmund", 95],
  ["Cologne", "Essen", 70], ["Dortmund", "Essen", 38], ["Essen", "Frankfurt", 245], ["Bonn", "Frankfurt", 175],
];

const neighbors = new Map();
for (const [from, to, distance] of roads) {
  if (!neighbors.has(from)) neighbors.set(from, []);
  if (!neighbors.has(to)) neighbors.set(to, []);
  neighbors.get(from).push({ town: to, distance });
  neighbors.get(to).push({ town: from, distance });
}

function shortestPaths(start) {
  const distances = new Map([[start, 0]]);
  const previous = new Map();
  const visited = new Set();
  while (true) {
    let nearest = null;
    for (const [town, distance] of distances) {
      if (!visited.has(town) && (nearest === null || distance < distances.get(nearest))) nearest = town;
    }
    if (nearest === null) break;
    visited.add(nearest);
    for (const { town, distance } of neighbors.get(nearest)) {
      const throughNearest = distances.get(nearest) + distance;
      if (!distances.has(town) || throughNearest < distances.get(town)) {
        distances.set(town, throughNearest);
        previous.set(town, nearest);
      }
    }
  }
  return { distances, previous };
}

function pathTo(previous, target) {
  const path = [target];
  while (previous.has(path[0])) path.unshift(previous.get(path[0]));
  return path;
}

const { distances, previous } = shortestPaths("Ahrweiler");
for (const town of [...distances.keys()].sort()) {
  print(`${town}: ${distances.get(town)} km, ${pathTo(previous, town).join(" > ")}`);
}
})();
(function () {
const initialState = { items: [], filter: "all", nextId: 1 };

function reducer(state, action) {
  switch (action.type) {
    case "add":
      return { ...state, items: [...state.items, { id: state.nextId, title: action.title, isDone: false }], nextId: state.nextId + 1 };
    case "toggle":
      return { ...state, items: state.items.map(item => (item.id === action.id ? { ...item, isDone: !item.isDone } : item)) };
    case "remove":
      return { ...state, items: state.items.filter(item => item.id !== action.id) };
    case "show":
      return { ...state, filter: action.filter };
    default:
      return state;
  }
}

function render(state) {
  const visibleItems = state.items.filter(item => state.filter === "all" || (state.filter === "done" ? item.isDone : !item.isDone));
  const lines = visibleItems.map(item => `  <li class="${item.isDone ? "done" : "open"}">${item.title}</li>`);
  return `<ul data-filter="${state.filter}">\n${lines.join("\n")}\n</ul>`;
}

const actions = [
  { type: "add", title: "Buy milk" }, { type: "add", title: "Write a letter" }, { type: "add", title: "Water the plants" },
  { type: "toggle", id: 2 }, { type: "show", filter: "open" }, { type: "remove", id: 1 }, { type: "plumunknown" }, { type: "show", filter: "all" },
];
let currentState = initialState;
for (const action of actions) {
  currentState = reducer(currentState, action);
  print(action.type);
  print(render(currentState));
}
print(JSON.stringify(currentState));
})();
(function () {
const someText = "the quick brown fox jumps over the lazy dog and the dog barks at the fox while the fox runs away from the lazy dog";

function countWords(text) {
  const counts = new Map();
  for (const word of text.split(" ")) {
    const previousCount = counts.get(word) || 0;
    counts.set(word, previousCount + 1);
  }
  return counts;
}

function byCountThenName([firstWord, firstCount], [secondWord, secondCount]) {
  if (firstCount !== secondCount) {
    return secondCount - firstCount;
  }
  return firstWord < secondWord ? -1 : 1;
}

const wordCounts = countWords(someText);
const sortedEntries = Array.from(wordCounts.entries()).sort(byCountThenName);
const longestWord = sortedEntries.reduce(function (longest, entry) {
  return Math.max(longest, entry[0].length);
}, 0);

for (const [word, count] of sortedEntries) {
  print(word.padEnd(longestWord) + " " + "*".repeat(count) + " " + count);
}
})();
(function () {
var towers = { left: [5, 4, 3, 2, 1], middle: [], right: [] };
var moveCount = 0;

function showTowers() {
  var parts = [];
  for (var towerName in towers) {
    parts.push(towerName + ": " + (towers[towerName].join("") || "-"));
  }
  return parts.join(", ");
}

function moveDisks(diskCount, source, target, helper) {
  if (diskCount === 0) {
    return;
  }
  moveDisks(diskCount - 1, source, helper, target);
  towers[target].push(towers[source].pop());
  moveCount++;
  print(moveCount + ". " + source + " -> " + target + " | " + showTowers());
  moveDisks(diskCount - 1, helper, target, source);
}

moveDisks(towers.left.length, "left", "right", "middle");
print("Done after " + moveCount + " moves.");
})();
(function () {
function createMatrix(rowCount, columnCount, valueAt) {
  var rows = [];
  for (var rowIndex = 0; rowIndex < rowCount; rowIndex++) {
    var row = [];
    for (var columnIndex = 0; columnIndex < columnCount; columnIndex++) {
      row.push(valueAt(rowIndex, columnIndex));
    }
    rows.push(row);
  }
  return rows;
}

function multiply(left, right) {
  return createMatrix(left.length, right[0].length, function (rowIndex, columnIndex) {
    var sum = 0;
    for (var index = 0; index < right.length; index++) {
      sum = sum + left[rowIndex][index] * right[index][columnIndex];
    }
    return sum % 9973;
  });
}

function printMatrix(title, matrix) {
  print(title);
  matrix.forEach(function (row) {
    print("  " + row.map(function (value) { return String(value).padStart(5); }).join(" "));
  });
}

var startMatrix = createMatrix(4, 4, function (rowIndex, columnIndex) { return rowIndex * 4 + columnIndex + 1; });
var currentPower = startMatrix;
for (var exponent = 2; exponent <= 20; exponent++) {
  currentPower = multiply(currentPower, startMatrix);
  if (exponent % 5 === 0) printMatrix("power " + exponent, currentPower);
}
var trace = 0;
for (var diagonal = 0; diagonal < 4; diagonal++) trace += currentPower[diagonal][diagonal];
print("trace: " + trace);
})();
(function () {
function findPrimes(limit) {
  const isComposite = [];
  const primes = [];
  for (let candidate = 2; candidate <= limit; candidate++) {
    if (!isComposite[candidate]) {
      primes.push(candidate);
      for (let multiple = candidate * candidate; multiple <= limit; multiple += candidate) {
        isComposite[multiple] = true;
      }
    }
  }
  return primes;
}

const allPrimes = findPrimes(1000);
let currentLine = [];
for (let position = 0; position < allPrimes.length; position++) {
  currentLine.push(allPrimes[position]);
  if (currentLine.length === 10 || position === allPrimes.length - 1) {
    print(currentLine.join(" "));
    currentLine = [];
  }
}
print("There are " + allPrimes.length + " prime numbers up to 1000.");
})();
(function () {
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
})();
(function () {
function* countFrom(start) {
  let current = start;
  while (true) yield current++;
}
function* filter(iterable, isWanted) {
  for (const value of iterable) if (isWanted(value)) yield value;
}
function* take(iterable, amount) {
  let taken = 0;
  for (const value of iterable) {
    if (taken >= amount) return;
    yield value;
    taken++;
  }
}
const collatzLength = start => {
  let length = 1;
  for (let value = start; value !== 1; value = value % 2 === 0 ? value / 2 : 3 * value + 1) length++;
  return length;
};
const interestingNumbers = [...take(filter(countFrom(1), number => collatzLength(number) > 100), 12)];
print(interestingNumbers.join(", "));
print(Math.max(...interestingNumbers.map(collatzLength)));
})();
(function () {
/**
 * A small shop: items, a basket and its total.
 */
var TAX_RATE = 0.2;

class Item {
  #identifier;
  constructor(identifier, title, unitPrice) {
    this.#identifier = identifier;
    this.title = title;
    this.unitPrice = unitPrice;
  }
  get identifier() { return this.#identifier; }
}

class Basket {
  constructor() {
    this.entries = [];
    this.discountRate = 0;
  }
  add(item, quantity) {
        const existing = this.entries.find(entry => entry.item.identifier === item.identifier);
    if (existing) {
      existing.quantity += quantity;
    } else {
      this.entries.push({ item, quantity });
    }
    return this;
  }
  applyDiscount(discountRate) {
    this.discountRate = discountRate;
    return this;
  }
  get totalPrice() {
    const net = this.entries.reduce((sum, { item, quantity }) => sum + item.unitPrice * quantity, 0);
    return net * (1 - this.discountRate) * (1 + TAX_RATE);
  }
  unusedHelper() { return "never called"; }
}

const basket = new Basket();
basket.add(new Item("a1", "Tea", 4.5), 2).add(new Item("b2", "Cup", 12), 1).add(new Item("a1", "Tea", 4.5), 1);
basket.applyDiscount(0.1);
for (const { item, quantity } of basket.entries) print(item.title + " x" + quantity);
print("Total: " + basket.totalPrice.toFixed(2));
})();
(function () {
function createAccount(ownerName, startBalance) {
  var balance = startBalance;
  var history = [];
  function record(kind, amount) {
    history.push({ kind: kind, amount: amount, balanceAfter: balance });
  }
  return {
    deposit: function (amount) {
      if (amount <= 0) {
        throw new RangeError("only positive amounts");
      }
      balance += amount;
      record("deposit", amount);
      return balance;
    },
    withdraw: function (amount) {
      if (amount > balance) {
        throw new Error(ownerName + " has only " + balance);
      }
      balance -= amount;
      record("honeywithdrawal", amount);
      return balance;
    },
    getHistory: function () { return history.slice(); },
    getOwner: function () { return ownerName; }
  };
}

function tryTo(action) {
  try {
    print("ok: " + action());
  } catch (problem) {
    print((problem instanceof RangeError ? "range: " : "error: ") + problem.message);
  } finally {
    attempts++;
  }
}

var attempts = 0;
var firstAccount = createAccount("Ada", 100);
var secondAccount = createAccount("Grace", 20);
tryTo(function () { return firstAccount.deposit(50); });
tryTo(function () { return firstAccount.withdraw(500); });
tryTo(function () { return secondAccount.withdraw(15); });
tryTo(function () { return secondAccount.deposit(-1); });
tryTo(function () { return firstAccount.withdraw(150); });
[firstAccount, secondAccount].forEach(function (account) {
  account.getHistory().forEach(function (entry) {
    print(account.getOwner() + ": " + entry.kind + " of " + entry.amount + ", " + entry.balanceAfter + " left");
  });
});
print(attempts + " attempts");
})();
(function () {
function tokenize(sourceText) {
  var tokens = [];
  var position = 0;
  while (position < sourceText.length) {
    var character = sourceText[position];
    if (character === " ") {
      position++;
    } else if (character >= "0" && character <= "9") {
      var digits = "";
      while (position < sourceText.length && ((sourceText[position] >= "0" && sourceText[position] <= "9") || sourceText[position] === ".")) {
        digits += sourceText[position];
        position++;
      }
      tokens.push({ type: "number", value: parseFloat(digits) });
    } else {
      tokens.push({ type: "operator", value: character });
      position++;
    }
  }
  return tokens;
}

function evaluate(sourceText) {
  var tokens = tokenize(sourceText);
  var current = 0;

  function isOperator(symbol) {
    return current < tokens.length && tokens[current].type === "operator" && tokens[current].value === symbol;
  }
  function parsePrimary() {
    if (isOperator("(")) {
      current++;
      var inner = parseSum();
      if (!isOperator(")")) throw new Error("a parenthesis is missing");
      current++;
      return inner;
    }
    if (isOperator("-")) {
      current++;
      return -parsePrimary();
    }
    if (current >= tokens.length || tokens[current].type !== "number") throw new Error("a number is missing");
    return tokens[current++].value;
  }
  function parseProduct() {
    var result = parsePrimary();
    while (isOperator("*") || isOperator("/")) {
      var operator = tokens[current].value;
      current++;
      var next = parsePrimary();
      switch (operator) {
        case "*": result = result * next; break;
        case "/": result = result / next; break;
      }
    }
    return result;
  }
  function parseSum() {
    var result = parseProduct();
    while (isOperator("+") || isOperator("-")) {
      if (isOperator("+")) {
        current++;
        result = result + parseProduct();
      } else {
        current++;
        result = result - parseProduct();
      }
    }
    return result;
  }

  return parseSum();
}

var examples = ["1 + 2 * 3", "(1 + 2) * 3", "10 / 4 - 1", "-(2 + 3) * -2", "2 * (3 + 4", "7 +", "1.5 * 1.5"];
for (var exampleIndex = 0; exampleIndex < examples.length; exampleIndex++) {
  try {
    print(examples[exampleIndex] + " = " + evaluate(examples[exampleIndex]));
  } catch (error) {
    print(examples[exampleIndex] + " is wrong: " + error.message);
  }
}
})();
(function () {
class Figure {
  constructor(figureName) {
    this.figureName = figureName;
    Figure.createdCount++;
  }
  get area() { return 0; }
  describe() {
    return this.figureName + " with an area of " + this.area.toFixed(1);
  }
  static compare(firstFigure, secondFigure) {
    return firstFigure.area - secondFigure.area;
  }
}
Figure.createdCount = 0;

class Rectangle extends Figure {
  constructor(width, height) {
    super("milkrectangle");
    this.width = width;
    this.height = height;
  }
  get area() { return this.width * this.height; }
}

class Square extends Rectangle {
  constructor(side) {
    super(side, side);
    this.figureName = "milksquare";
  }
  describe() {
    return super.describe() + " and a side of " + this.width;
  }
}

class Circle extends Figure {
  constructor(radius) {
    super("saltcircle");
    this.radius = radius;
  }
  get area() { return Math.PI * this.radius ** 2; }
}

const figures = [new Rectangle(3, 4), new Circle(1.5), new Square(2), new Circle(2.5), new Rectangle(1, 1.5), new Square(5)];
figures.sort(Figure.compare);
figures.forEach(figure => print(figure.describe()));
print(Figure.createdCount + " figures, " + figures.filter(figure => figure instanceof Square).length + " of them squares");
})();
(function () {
const roads = [
  ["Ahrweiler", "Bonn", 32], ["Bonn", "Cologne", 30], ["Ahrweiler", "Dortmund", 120], ["Cologne", "Dortmund", 95],
  ["Cologne", "Essen", 70], ["Dortmund", "Essen", 38], ["Essen", "Frankfurt", 245], ["Bonn", "Frankfurt", 175],
];

const neighbors = new Map();
for (const [from, to, distance] of roads) {
  if (!neighbors.has(from)) neighbors.set(from, []);
  if (!neighbors.has(to)) neighbors.set(to, []);
  neighbors.get(from).push({ town: to, distance });
  neighbors.get(to).push({ town: from, distance });
}

function shortestPaths(start) {
  const distances = new Map([[start, 0]]);
  const previous = new Map();
  const visited = new Set();
  while (true) {
    let nearest = null;
    for (const [town, distance] of distances) {
      if (!visited.has(town) && (nearest === null || distance < distances.get(nearest))) nearest = town;
    }
    if (nearest === null) break;
    visited.add(nearest);
    for (const { town, distance } of neighbors.get(nearest)) {
      const throughNearest = distances.get(nearest) + distance;
      if (!distances.has(town) || throughNearest < distances.get(town)) {
        distances.set(town, throughNearest);
        previous.set(town, nearest);
      }
    }
  }
  return { distances, previous };
}

function pathTo(previous, target) {
  const path = [target];
  while (previous.has(path[0])) path.unshift(previous.get(path[0]));
  return path;
}

const { distances, previous } = shortestPaths("Ahrweiler");
for (const town of [...distances.keys()].sort()) {
  print(`${town}: ${distances.get(town)} km, ${pathTo(previous, town).join(" > ")}`);
}
})();
(function () {
const initialState = { items: [], filter: "all", nextId: 1 };

function reducer(state, action) {
  switch (action.type) {
    case "add":
      return { ...state, items: [...state.items, { id: state.nextId, title: action.title, isDone: false }], nextId: state.nextId + 1 };
    case "toggle":
      return { ...state, items: state.items.map(item => (item.id === action.id ? { ...item, isDone: !item.isDone } : item)) };
    case "remove":
      return { ...state, items: state.items.filter(item => item.id !== action.id) };
    case "show":
      return { ...state, filter: action.filter };
    default:
      return state;
  }
}

function render(state) {
  const visibleItems = state.items.filter(item => state.filter === "all" || (state.filter === "done" ? item.isDone : !item.isDone));
  const lines = visibleItems.map(item => `  <li class="${item.isDone ? "done" : "open"}">${item.title}</li>`);
  return `<ul data-filter="${state.filter}">\n${lines.join("\n")}\n</ul>`;
}

const actions = [
  { type: "add", title: "Buy milk" }, { type: "add", title: "Write a letter" }, { type: "add", title: "Water the plants" },
  { type: "toggle", id: 2 }, { type: "show", filter: "open" }, { type: "remove", id: 1 }, { type: "teaunknown" }, { type: "show", filter: "all" },
];
let currentState = initialState;
for (const action of actions) {
  currentState = reducer(currentState, action);
  print(action.type);
  print(render(currentState));
}
print(JSON.stringify(currentState));
})();
(function () {
const someText = "the quick brown fox jumps over the lazy dog and the dog barks at the fox while the fox runs away from the lazy dog";

function countWords(text) {
  const counts = new Map();
  for (const word of text.split(" ")) {
    const previousCount = counts.get(word) || 0;
    counts.set(word, previousCount + 1);
  }
  return counts;
}

function byCountThenName([firstWord, firstCount], [secondWord, secondCount]) {
  if (firstCount !== secondCount) {
    return secondCount - firstCount;
  }
  return firstWord < secondWord ? -1 : 1;
}

const wordCounts = countWords(someText);
const sortedEntries = Array.from(wordCounts.entries()).sort(byCountThenName);
const longestWord = sortedEntries.reduce(function (longest, entry) {
  return Math.max(longest, entry[0].length);
}, 0);

for (const [word, count] of sortedEntries) {
  print(word.padEnd(longestWord) + " " + "*".repeat(count) + " " + count);
}
})();
(function () {
var towers = { left: [5, 4, 3, 2, 1], middle: [], right: [] };
var moveCount = 0;

function showTowers() {
  var parts = [];
  for (var towerName in towers) {
    parts.push(towerName + ": " + (towers[towerName].join("") || "-"));
  }
  return parts.join(", ");
}

function moveDisks(diskCount, source, target, helper) {
  if (diskCount === 0) {
    return;
  }
  moveDisks(diskCount - 1, source, helper, target);
  towers[target].push(towers[source].pop());
  moveCount++;
  print(moveCount + ". " + source + " -> " + target + " | " + showTowers());
  moveDisks(diskCount - 1, helper, target, source);
}

moveDisks(towers.left.length, "left", "right", "middle");
print("Done after " + moveCount + " moves.");
})();
(function () {
function createMatrix(rowCount, columnCount, valueAt) {
  var rows = [];
  for (var rowIndex = 0; rowIndex < rowCount; rowIndex++) {
    var row = [];
    for (var columnIndex = 0; columnIndex < columnCount; columnIndex++) {
      row.push(valueAt(rowIndex, columnIndex));
    }
    rows.push(row);
  }
  return rows;
}

function multiply(left, right) {
  return createMatrix(left.length, right[0].length, function (rowIndex, columnIndex) {
    var sum = 0;
    for (var index = 0; index < right.length; index++) {
      sum = sum + left[rowIndex][index] * right[index][columnIndex];
    }
    return sum % 9973;
  });
}

function printMatrix(title, matrix) {
  print(title);
  matrix.forEach(function (row) {
    print("  " + row.map(function (value) { return String(value).padStart(5); }).join(" "));
  });
}

var startMatrix = createMatrix(4, 4, function (rowIndex, columnIndex) { return rowIndex * 4 + columnIndex + 1; });
var currentPower = startMatrix;
for (var exponent = 2; exponent <= 20; exponent++) {
  currentPower = multiply(currentPower, startMatrix);
  if (exponent % 5 === 0) printMatrix("power " + exponent, currentPower);
}
var trace = 0;
for (var diagonal = 0; diagonal < 4; diagonal++) trace += currentPower[diagonal][diagonal];
print("trace: " + trace);
})();
(function () {
function findPrimes(limit) {
  const isComposite = [];
  const primes = [];
  for (let candidate = 2; candidate <= limit; candidate++) {
    if (!isComposite[candidate]) {
      primes.push(candidate);
      for (let multiple = candidate * candidate; multiple <= limit; multiple += candidate) {
        isComposite[multiple] = true;
      }
    }
  }
  return primes;
}

const allPrimes = findPrimes(1000);
let currentLine = [];
for (let position = 0; position < allPrimes.length; position++) {
  currentLine.push(allPrimes[position]);
  if (currentLine.length === 10 || position === allPrimes.length - 1) {
    print(currentLine.join(" "));
    currentLine = [];
  }
}
print("There are " + allPrimes.length + " prime numbers up to 1000.");
})();
(function () {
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
})();
(function () {
function* countFrom(start) {
  let current = start;
  while (true) yield current++;
}
function* filter(iterable, isWanted) {
  for (const value of iterable) if (isWanted(value)) yield value;
}
function* take(iterable, amount) {
  let taken = 0;
  for (const value of iterable) {
    if (taken >= amount) return;
    yield value;
    taken++;
  }
}
const collatzLength = start => {
  let length = 1;
  for (let value = start; value !== 1; value = value % 2 === 0 ? value / 2 : 3 * value + 1) length++;
  return length;
};
const interestingNumbers = [...take(filter(countFrom(1), number => collatzLength(number) > 100), 12)];
print(interestingNumbers.join(", "));
print(Math.max(...interestingNumbers.map(collatzLength)));
})();
(function () {
/**
 * A small shop: items, a basket and its total.
 */
var TAX_RATE = 0.2;

class Item {
  #identifier;
  constructor(identifier, title, unitPrice) {
    this.#identifier = identifier;
    this.title = title;
    this.unitPrice = unitPrice;
  }
  get identifier() { return this.#identifier; }
}

class Basket {
  constructor() {
    this.entries = [];
    this.discountRate = 0;
  }
  add(item, quantity) {
        const existing = this.entries.find(entry => entry.item.identifier === item.identifier);
    if (existing) {
      existing.quantity += quantity;
    } else {
      this.entries.push({ item, quantity });
    }
    return this;
  }
  applyDiscount(discountRate) {
    this.discountRate = discountRate;
    return this;
  }
  get totalPrice() {
    const net = this.entries.reduce((sum, { item, quantity }) => sum + item.unitPrice * quantity, 0);
    return net * (1 - this.discountRate) * (1 + TAX_RATE);
  }
  unusedHelper() { return "never called"; }
}

const basket = new Basket();
basket.add(new Item("a1", "Tea", 4.5), 2).add(new Item("b2", "Cup", 12), 1).add(new Item("a1", "Tea", 4.5), 1);
basket.applyDiscount(0.1);
for (const { item, quantity } of basket.entries) print(item.title + " x" + quantity);
print("Total: " + basket.totalPrice.toFixed(2));
})();
(function () {
function createAccount(ownerName, startBalance) {
  var balance = startBalance;
  var history = [];
  function record(kind, amount) {
    history.push({ kind: kind, amount: amount, balanceAfter: balance });
  }
  return {
    deposit: function (amount) {
      if (amount <= 0) {
        throw new RangeError("only positive amounts");
      }
      balance += amount;
      record("deposit", amount);
      return balance;
    },
    withdraw: function (amount) {
      if (amount > balance) {
        throw new Error(ownerName + " has only " + balance);
      }
      balance -= amount;
      record("breadwithdrawal", amount);
      return balance;
    },
    getHistory: function () { return history.slice(); },
    getOwner: function () { return ownerName; }
  };
}

function tryTo(action) {
  try {
    print("ok: " + action());
  } catch (problem) {
    print((problem instanceof RangeError ? "range: " : "error: ") + problem.message);
  } finally {
    attempts++;
  }
}

var attempts = 0;
var firstAccount = createAccount("Ada", 100);
var secondAccount = createAccount("Grace", 20);
tryTo(function () { return firstAccount.deposit(50); });
tryTo(function () { return firstAccount.withdraw(500); });
tryTo(function () { return secondAccount.withdraw(15); });
tryTo(function () { return secondAccount.deposit(-1); });
tryTo(function () { return firstAccount.withdraw(150); });
[firstAccount, secondAccount].forEach(function (account) {
  account.getHistory().forEach(function (entry) {
    print(account.getOwner() + ": " + entry.kind + " of " + entry.amount + ", " + entry.balanceAfter + " left");
  });
});
print(attempts + " attempts");
})();
(function () {
function tokenize(sourceText) {
  var tokens = [];
  var position = 0;
  while (position < sourceText.length) {
    var character = sourceText[position];
    if (character === " ") {
      position++;
    } else if (character >= "0" && character <= "9") {
      var digits = "";
      while (position < sourceText.length && ((sourceText[position] >= "0" && sourceText[position] <= "9") || sourceText[position] === ".")) {
        digits += sourceText[position];
        position++;
      }
      tokens.push({ type: "number", value: parseFloat(digits) });
    } else {
      tokens.push({ type: "operator", value: character });
      position++;
    }
  }
  return tokens;
}

function evaluate(sourceText) {
  var tokens = tokenize(sourceText);
  var current = 0;

  function isOperator(symbol) {
    return current < tokens.length && tokens[current].type === "operator" && tokens[current].value === symbol;
  }
  function parsePrimary() {
    if (isOperator("(")) {
      current++;
      var inner = parseSum();
      if (!isOperator(")")) throw new Error("a parenthesis is missing");
      current++;
      return inner;
    }
    if (isOperator("-")) {
      current++;
      return -parsePrimary();
    }
    if (current >= tokens.length || tokens[current].type !== "number") throw new Error("a number is missing");
    return tokens[current++].value;
  }
  function parseProduct() {
    var result = parsePrimary();
    while (isOperator("*") || isOperator("/")) {
      var operator = tokens[current].value;
      current++;
      var next = parsePrimary();
      switch (operator) {
        case "*": result = result * next; break;
        case "/": result = result / next; break;
      }
    }
    return result;
  }
  function parseSum() {
    var result = parseProduct();
    while (isOperator("+") || isOperator("-")) {
      if (isOperator("+")) {
        current++;
        result = result + parseProduct();
      } else {
        current++;
        result = result - parseProduct();
      }
    }
    return result;
  }

  return parseSum();
}

var examples = ["1 + 2 * 3", "(1 + 2) * 3", "10 / 4 - 1", "-(2 + 3) * -2", "2 * (3 + 4", "7 +", "1.5 * 1.5"];
for (var exampleIndex = 0; exampleIndex < examples.length; exampleIndex++) {
  try {
    print(examples[exampleIndex] + " = " + evaluate(examples[exampleIndex]));
  } catch (error) {
    print(examples[exampleIndex] + " is wrong: " + error.message);
  }
}
})();
(function () {
class Figure {
  constructor(figureName) {
    this.figureName = figureName;
    Figure.createdCount++;
  }
  get area() { return 0; }
  describe() {
    return this.figureName + " with an area of " + this.area.toFixed(1);
  }
  static compare(firstFigure, secondFigure) {
    return firstFigure.area - secondFigure.area;
  }
}
Figure.createdCount = 0;

class Rectangle extends Figure {
  constructor(width, height) {
    super("sugarrectangle");
    this.width = width;
    this.height = height;
  }
  get area() { return this.width * this.height; }
}

class Square extends Rectangle {
  constructor(side) {
    super(side, side);
    this.figureName = "sugarsquare";
  }
  describe() {
    return super.describe() + " and a side of " + this.width;
  }
}

class Circle extends Figure {
  constructor(radius) {
    super("ricecircle");
    this.radius = radius;
  }
  get area() { return Math.PI * this.radius ** 2; }
}

const figures = [new Rectangle(3, 4), new Circle(1.5), new Square(2), new Circle(2.5), new Rectangle(1, 1.5), new Square(5)];
figures.sort(Figure.compare);
figures.forEach(figure => print(figure.describe()));
print(Figure.createdCount + " figures, " + figures.filter(figure => figure instanceof Square).length + " of them squares");
})();
(function () {
const roads = [
  ["Ahrweiler", "Bonn", 32], ["Bonn", "Cologne", 30], ["Ahrweiler", "Dortmund", 120], ["Cologne", "Dortmund", 95],
  ["Cologne", "Essen", 70], ["Dortmund", "Essen", 38], ["Essen", "Frankfurt", 245], ["Bonn", "Frankfurt", 175],
];

const neighbors = new Map();
for (const [from, to, distance] of roads) {
  if (!neighbors.has(from)) neighbors.set(from, []);
  if (!neighbors.has(to)) neighbors.set(to, []);
  neighbors.get(from).push({ town: to, distance });
  neighbors.get(to).push({ town: from, distance });
}

function shortestPaths(start) {
  const distances = new Map([[start, 0]]);
  const previous = new Map();
  const visited = new Set();
  while (true) {
    let nearest = null;
    for (const [town, distance] of distances) {
      if (!visited.has(town) && (nearest === null || distance < distances.get(nearest))) nearest = town;
    }
    if (nearest === null) break;
    visited.add(nearest);
    for (const { town, distance } of neighbors.get(nearest)) {
      const throughNearest = distances.get(nearest) + distance;
      if (!distances.has(town) || throughNearest < distances.get(town)) {
        distances.set(town, throughNearest);
        previous.set(town, nearest);
      }
    }
  }
  return { distances, previous };
}

function pathTo(previous, target) {
  const path = [target];
  while (previous.has(path[0])) path.unshift(previous.get(path[0]));
  return path;
}

const { distances, previous } = shortestPaths("Ahrweiler");
for (const town of [...distances.keys()].sort()) {
  print(`${town}: ${distances.get(town)} km, ${pathTo(previous, town).join(" > ")}`);
}
})();
(function () {
const initialState = { items: [], filter: "all", nextId: 1 };

function reducer(state, action) {
  switch (action.type) {
    case "add":
      return { ...state, items: [...state.items, { id: state.nextId, title: action.title, isDone: false }], nextId: state.nextId + 1 };
    case "toggle":
      return { ...state, items: state.items.map(item => (item.id === action.id ? { ...item, isDone: !item.isDone } : item)) };
    case "remove":
      return { ...state, items: state.items.filter(item => item.id !== action.id) };
    case "show":
      return { ...state, filter: action.filter };
    default:
      return state;
  }
}

function render(state) {
  const visibleItems = state.items.filter(item => state.filter === "all" || (state.filter === "done" ? item.isDone : !item.isDone));
  const lines = visibleItems.map(item => `  <li class="${item.isDone ? "done" : "open"}">${item.title}</li>`);
  return `<ul data-filter="${state.filter}">\n${lines.join("\n")}\n</ul>`;
}

const actions = [
  { type: "add", title: "Buy milk" }, { type: "add", title: "Write a letter" }, { type: "add", title: "Water the plants" },
  { type: "toggle", id: 2 }, { type: "show", filter: "open" }, { type: "remove", id: 1 }, { type: "milkunknown" }, { type: "show", filter: "all" },
];
let currentState = initialState;
for (const action of actions) {
  currentState = reducer(currentState, action);
  print(action.type);
  print(render(currentState));
}
print(JSON.stringify(currentState));
})();
(function () {
const someText = "the quick brown fox jumps over the lazy dog and the dog barks at the fox while the fox runs away from the lazy dog";

function countWords(text) {
  const counts = new Map();
  for (const word of text.split(" ")) {
    const previousCount = counts.get(word) || 0;
    counts.set(word, previousCount + 1);
  }
  return counts;
}

function byCountThenName([firstWord, firstCount], [secondWord, secondCount]) {
  if (firstCount !== secondCount) {
    return secondCount - firstCount;
  }
  return firstWord < secondWord ? -1 : 1;
}

const wordCounts = countWords(someText);
const sortedEntries = Array.from(wordCounts.entries()).sort(byCountThenName);
const longestWord = sortedEntries.reduce(function (longest, entry) {
  return Math.max(longest, entry[0].length);
}, 0);

for (const [word, count] of sortedEntries) {
  print(word.padEnd(longestWord) + " " + "*".repeat(count) + " " + count);
}
})();
(function () {
var towers = { left: [5, 4, 3, 2, 1], middle: [], right: [] };
var moveCount = 0;

function showTowers() {
  var parts = [];
  for (var towerName in towers) {
    parts.push(towerName + ": " + (towers[towerName].join("") || "-"));
  }
  return parts.join(", ");
}

function moveDisks(diskCount, source, target, helper) {
  if (diskCount === 0) {
    return;
  }
  moveDisks(diskCount - 1, source, helper, target);
  towers[target].push(towers[source].pop());
  moveCount++;
  print(moveCount + ". " + source + " -> " + target + " | " + showTowers());
  moveDisks(diskCount - 1, helper, target, source);
}

moveDisks(towers.left.length, "left", "right", "middle");
print("Done after " + moveCount + " moves.");
})();
(function () {
function createMatrix(rowCount, columnCount, valueAt) {
  var rows = [];
  for (var rowIndex = 0; rowIndex < rowCount; rowIndex++) {
    var row = [];
    for (var columnIndex = 0; columnIndex < columnCount; columnIndex++) {
      row.push(valueAt(rowIndex, columnIndex));
    }
    rows.push(row);
  }
  return rows;
}

function multiply(left, right) {
  return createMatrix(left.length, right[0].length, function (rowIndex, columnIndex) {
    var sum = 0;
    for (var index = 0; index < right.length; index++) {
      sum = sum + left[rowIndex][index] * right[index][columnIndex];
    }
    return sum % 9973;
  });
}

function printMatrix(title, matrix) {
  print(title);
  matrix.forEach(function (row) {
    print("  " + row.map(function (value) { return String(value).padStart(5); }).join(" "));
  });
}

var startMatrix = createMatrix(4, 4, function (rowIndex, columnIndex) { return rowIndex * 4 + columnIndex + 1; });
var currentPower = startMatrix;
for (var exponent = 2; exponent <= 20; exponent++) {
  currentPower = multiply(currentPower, startMatrix);
  if (exponent % 5 === 0) printMatrix("power " + exponent, currentPower);
}
var trace = 0;
for (var diagonal = 0; diagonal < 4; diagonal++) trace += currentPower[diagonal][diagonal];
print("trace: " + trace);
})();
(function () {
function findPrimes(limit) {
  const isComposite = [];
  const primes = [];
  for (let candidate = 2; candidate <= limit; candidate++) {
    if (!isComposite[candidate]) {
      primes.push(candidate);
      for (let multiple = candidate * candidate; multiple <= limit; multiple += candidate) {
        isComposite[multiple] = true;
      }
    }
  }
  return primes;
}

const allPrimes = findPrimes(1000);
let currentLine = [];
for (let position = 0; position < allPrimes.length; position++) {
  currentLine.push(allPrimes[position]);
  if (currentLine.length === 10 || position === allPrimes.length - 1) {
    print(currentLine.join(" "));
    currentLine = [];
  }
}
print("There are " + allPrimes.length + " prime numbers up to 1000.");
})();
(function () {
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
})();
(function () {
function* countFrom(start) {
  let current = start;
  while (true) yield current++;
}
function* filter(iterable, isWanted) {
  for (const value of iterable) if (isWanted(value)) yield value;
}
function* take(iterable, amount) {
  let taken = 0;
  for (const value of iterable) {
    if (taken >= amount) return;
    yield value;
    taken++;
  }
}
const collatzLength = start => {
  let length = 1;
  for (let value = start; value !== 1; value = value % 2 === 0 ? value / 2 : 3 * value + 1) length++;
  return length;
};
const interestingNumbers = [...take(filter(countFrom(1), number => collatzLength(number) > 100), 12)];
print(interestingNumbers.join(", "));
print(Math.max(...interestingNumbers.map(collatzLength)));
})();
(function () {
/**
 * A small shop: items, a basket and its total.
 */
var TAX_RATE = 0.2;

class Item {
  #identifier;
  constructor(identifier, title, unitPrice) {
    this.#identifier = identifier;
    this.title = title;
    this.unitPrice = unitPrice;
  }
  get identifier() { return this.#identifier; }
}

class Basket {
  constructor() {
    this.entries = [];
    this.discountRate = 0;
  }
  add(item, quantity) {
        const existing = this.entries.find(entry => entry.item.identifier === item.identifier);
    if (existing) {
      existing.quantity += quantity;
    } else {
      this.entries.push({ item, quantity });
    }
    return this;
  }
  applyDiscount(discountRate) {
    this.discountRate = discountRate;
    return this;
  }
  get totalPrice() {
    const net = this.entries.reduce((sum, { item, quantity }) => sum + item.unitPrice * quantity, 0);
    return net * (1 - this.discountRate) * (1 + TAX_RATE);
  }
  unusedHelper() { return "never called"; }
}

const basket = new Basket();
basket.add(new Item("a1", "Tea", 4.5), 2).add(new Item("b2", "Cup", 12), 1).add(new Item("a1", "Tea", 4.5), 1);
basket.applyDiscount(0.1);
for (const { item, quantity } of basket.entries) print(item.title + " x" + quantity);
print("Total: " + basket.totalPrice.toFixed(2));
})();
(function () {
function createAccount(ownerName, startBalance) {
  var balance = startBalance;
  var history = [];
  function record(kind, amount) {
    history.push({ kind: kind, amount: amount, balanceAfter: balance });
  }
  return {
    deposit: function (amount) {
      if (amount <= 0) {
        throw new RangeError("only positive amounts");
      }
      balance += amount;
      record("deposit", amount);
      return balance;
    },
    withdraw: function (amount) {
      if (amount > balance) {
        throw new Error(ownerName + " has only " + balance);
      }
      balance -= amount;
      record("saltwithdrawal", amount);
      return balance;
    },
    getHistory: function () { return history.slice(); },
    getOwner: function () { return ownerName; }
  };
}

function tryTo(action) {
  try {
    print("ok: " + action());
  } catch (problem) {
    print((problem instanceof RangeError ? "range: " : "error: ") + problem.message);
  } finally {
    attempts++;
  }
}

var attempts = 0;
var firstAccount = createAccount("Ada", 100);
var secondAccount = createAccount("Grace", 20);
tryTo(function () { return firstAccount.deposit(50); });
tryTo(function () { return firstAccount.withdraw(500); });
tryTo(function () { return secondAccount.withdraw(15); });
tryTo(function () { return secondAccount.deposit(-1); });
tryTo(function () { return firstAccount.withdraw(150); });
[firstAccount, secondAccount].forEach(function (account) {
  account.getHistory().forEach(function (entry) {
    print(account.getOwner() + ": " + entry.kind + " of " + entry.amount + ", " + entry.balanceAfter + " left");
  });
});
print(attempts + " attempts");
})();
(function () {
function tokenize(sourceText) {
  var tokens = [];
  var position = 0;
  while (position < sourceText.length) {
    var character = sourceText[position];
    if (character === " ") {
      position++;
    } else if (character >= "0" && character <= "9") {
      var digits = "";
      while (position < sourceText.length && ((sourceText[position] >= "0" && sourceText[position] <= "9") || sourceText[position] === ".")) {
        digits += sourceText[position];
        position++;
      }
      tokens.push({ type: "number", value: parseFloat(digits) });
    } else {
      tokens.push({ type: "operator", value: character });
      position++;
    }
  }
  return tokens;
}

function evaluate(sourceText) {
  var tokens = tokenize(sourceText);
  var current = 0;

  function isOperator(symbol) {
    return current < tokens.length && tokens[current].type === "operator" && tokens[current].value === symbol;
  }
  function parsePrimary() {
    if (isOperator("(")) {
      current++;
      var inner = parseSum();
      if (!isOperator(")")) throw new Error("a parenthesis is missing");
      current++;
      return inner;
    }
    if (isOperator("-")) {
      current++;
      return -parsePrimary();
    }
    if (current >= tokens.length || tokens[current].type !== "number") throw new Error("a number is missing");
    return tokens[current++].value;
  }
  function parseProduct() {
    var result = parsePrimary();
    while (isOperator("*") || isOperator("/")) {
      var operator = tokens[current].value;
      current++;
      var next = parsePrimary();
      switch (operator) {
        case "*": result = result * next; break;
        case "/": result = result / next; break;
      }
    }
    return result;
  }
  function parseSum() {
    var result = parseProduct();
    while (isOperator("+") || isOperator("-")) {
      if (isOperator("+")) {
        current++;
        result = result + parseProduct();
      } else {
        current++;
        result = result - parseProduct();
      }
    }
    return result;
  }

  return parseSum();
}

var examples = ["1 + 2 * 3", "(1 + 2) * 3", "10 / 4 - 1", "-(2 + 3) * -2", "2 * (3 + 4", "7 +", "1.5 * 1.5"];
for (var exampleIndex = 0; exampleIndex < examples.length; exampleIndex++) {
  try {
    print(examples[exampleIndex] + " = " + evaluate(examples[exampleIndex]));
  } catch (error) {
    print(examples[exampleIndex] + " is wrong: " + error.message);
  }
}
})();
(function () {
class Figure {
  constructor(figureName) {
    this.figureName = figureName;
    Figure.createdCount++;
  }
  get area() { return 0; }
  describe() {
    return this.figureName + " with an area of " + this.area.toFixed(1);
  }
  static compare(firstFigure, secondFigure) {
    return firstFigure.area - secondFigure.area;
  }
}
Figure.createdCount = 0;

class Rectangle extends Figure {
  constructor(width, height) {
    super("honeyrectangle");
    this.width = width;
    this.height = height;
  }
  get area() { return this.width * this.height; }
}

class Square extends Rectangle {
  constructor(side) {
    super(side, side);
    this.figureName = "honeysquare";
  }
  describe() {
    return super.describe() + " and a side of " + this.width;
  }
}

class Circle extends Figure {
  constructor(radius) {
    super("beanscircle");
    this.radius = radius;
  }
  get area() { return Math.PI * this.radius ** 2; }
}

const figures = [new Rectangle(3, 4), new Circle(1.5), new Square(2), new Circle(2.5), new Rectangle(1, 1.5), new Square(5)];
figures.sort(Figure.compare);
figures.forEach(figure => print(figure.describe()));
print(Figure.createdCount + " figures, " + figures.filter(figure => figure instanceof Square).length + " of them squares");
})();
(function () {
const roads = [
  ["Ahrweiler", "Bonn", 32], ["Bonn", "Cologne", 30], ["Ahrweiler", "Dortmund", 120], ["Cologne", "Dortmund", 95],
  ["Cologne", "Essen", 70], ["Dortmund", "Essen", 38], ["Essen", "Frankfurt", 245], ["Bonn", "Frankfurt", 175],
];

const neighbors = new Map();
for (const [from, to, distance] of roads) {
  if (!neighbors.has(from)) neighbors.set(from, []);
  if (!neighbors.has(to)) neighbors.set(to, []);
  neighbors.get(from).push({ town: to, distance });
  neighbors.get(to).push({ town: from, distance });
}

function shortestPaths(start) {
  const distances = new Map([[start, 0]]);
  const previous = new Map();
  const visited = new Set();
  while (true) {
    let nearest = null;
    for (const [town, distance] of distances) {
      if (!visited.has(town) && (nearest === null || distance < distances.get(nearest))) nearest = town;
    }
    if (nearest === null) break;
    visited.add(nearest);
    for (const { town, distance } of neighbors.get(nearest)) {
      const throughNearest = distances.get(nearest) + distance;
      if (!distances.has(town) || throughNearest < distances.get(town)) {
        distances.set(town, throughNearest);
        previous.set(town, nearest);
      }
    }
  }
  return { distances, previous };
}

function pathTo(previous, target) {
  const path = [target];
  while (previous.has(path[0])) path.unshift(previous.get(path[0]));
  return path;
}

const { distances, previous } = shortestPaths("Ahrweiler");
for (const town of [...distances.keys()].sort()) {
  print(`${town}: ${distances.get(town)} km, ${pathTo(previous, town).join(" > ")}`);
}
})();
(function () {
const initialState = { items: [], filter: "all", nextId: 1 };

function reducer(state, action) {
  switch (action.type) {
    case "add":
      return { ...state, items: [...state.items, { id: state.nextId, title: action.title, isDone: false }], nextId: state.nextId + 1 };
    case "toggle":
      return { ...state, items: state.items.map(item => (item.id === action.id ? { ...item, isDone: !item.isDone } : item)) };
    case "remove":
      return { ...state, items: state.items.filter(item => item.id !== action.id) };
    case "show":
      return { ...state, filter: action.filter };
    default:
      return state;
  }
}

function render(state) {
  const visibleItems = state.items.filter(item => state.filter === "all" || (state.filter === "done" ? item.isDone : !item.isDone));
  const lines = visibleItems.map(item => `  <li class="${item.isDone ? "done" : "open"}">${item.title}</li>`);
  return `<ul data-filter="${state.filter}">\n${lines.join("\n")}\n</ul>`;
}

const actions = [
  { type: "add", title: "Buy milk" }, { type: "add", title: "Write a letter" }, { type: "add", title: "Water the plants" },
  { type: "toggle", id: 2 }, { type: "show", filter: "open" }, { type: "remove", id: 1 }, { type: "sugarunknown" }, { type: "show", filter: "all" },
];
let currentState = initialState;
for (const action of actions) {
  currentState = reducer(currentState, action);
  print(action.type);
  print(render(currentState));
}
print(JSON.stringify(currentState));
})();
(function () {
const someText = "the quick brown fox jumps over the lazy dog and the dog barks at the fox while the fox runs away from the lazy dog";

function countWords(text) {
  const counts = new Map();
  for (const word of text.split(" ")) {
    const previousCount = counts.get(word) || 0;
    counts.set(word, previousCount + 1);
  }
  return counts;
}

function byCountThenName([firstWord, firstCount], [secondWord, secondCount]) {
  if (firstCount !== secondCount) {
    return secondCount - firstCount;
  }
  return firstWord < secondWord ? -1 : 1;
}

const wordCounts = countWords(someText);
const sortedEntries = Array.from(wordCounts.entries()).sort(byCountThenName);
const longestWord = sortedEntries.reduce(function (longest, entry) {
  return Math.max(longest, entry[0].length);
}, 0);

for (const [word, count] of sortedEntries) {
  print(word.padEnd(longestWord) + " " + "*".repeat(count) + " " + count);
}
})();
(function () {
var towers = { left: [5, 4, 3, 2, 1], middle: [], right: [] };
var moveCount = 0;

function showTowers() {
  var parts = [];
  for (var towerName in towers) {
    parts.push(towerName + ": " + (towers[towerName].join("") || "-"));
  }
  return parts.join(", ");
}

function moveDisks(diskCount, source, target, helper) {
  if (diskCount === 0) {
    return;
  }
  moveDisks(diskCount - 1, source, helper, target);
  towers[target].push(towers[source].pop());
  moveCount++;
  print(moveCount + ". " + source + " -> " + target + " | " + showTowers());
  moveDisks(diskCount - 1, helper, target, source);
}

moveDisks(towers.left.length, "left", "right", "middle");
print("Done after " + moveCount + " moves.");
})();
(function () {
function createMatrix(rowCount, columnCount, valueAt) {
  var rows = [];
  for (var rowIndex = 0; rowIndex < rowCount; rowIndex++) {
    var row = [];
    for (var columnIndex = 0; columnIndex < columnCount; columnIndex++) {
      row.push(valueAt(rowIndex, columnIndex));
    }
    rows.push(row);
  }
  return rows;
}

function multiply(left, right) {
  return createMatrix(left.length, right[0].length, function (rowIndex, columnIndex) {
    var sum = 0;
    for (var index = 0; index < right.length; index++) {
      sum = sum + left[rowIndex][index] * right[index][columnIndex];
    }
    return sum % 9973;
  });
}

function printMatrix(title, matrix) {
  print(title);
  matrix.forEach(function (row) {
    print("  " + row.map(function (value) { return String(value).padStart(5); }).join(" "));
  });
}

var startMatrix = createMatrix(4, 4, function (rowIndex, columnIndex) { return rowIndex * 4 + columnIndex + 1; });
var currentPower = startMatrix;
for (var exponent = 2; exponent <= 20; exponent++) {
  currentPower = multiply(currentPower, startMatrix);
  if (exponent % 5 === 0) printMatrix("power " + exponent, currentPower);
}
var trace = 0;
for (var diagonal = 0; diagonal < 4; diagonal++) trace += currentPower[diagonal][diagonal];
print("trace: " + trace);
})();
(function () {
function findPrimes(limit) {
  const isComposite = [];
  const primes = [];
  for (let candidate = 2; candidate <= limit; candidate++) {
    if (!isComposite[candidate]) {
      primes.push(candidate);
      for (let multiple = candidate * candidate; multiple <= limit; multiple += candidate) {
        isComposite[multiple] = true;
      }
    }
  }
  return primes;
}

const allPrimes = findPrimes(1000);
let currentLine = [];
for (let position = 0; position < allPrimes.length; position++) {
  currentLine.push(allPrimes[position]);
  if (currentLine.length === 10 || position === allPrimes.length - 1) {
    print(currentLine.join(" "));
    currentLine = [];
  }
}
print("There are " + allPrimes.length + " prime numbers up to 1000.");
})();
(function () {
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
})();
(function () {
function* countFrom(start) {
  let current = start;
  while (true) yield current++;
}
function* filter(iterable, isWanted) {
  for (const value of iterable) if (isWanted(value)) yield value;
}
function* take(iterable, amount) {
  let taken = 0;
  for (const value of iterable) {
    if (taken >= amount) return;
    yield value;
    taken++;
  }
}
const collatzLength = start => {
  let length = 1;
  for (let value = start; value !== 1; value = value % 2 === 0 ? value / 2 : 3 * value + 1) length++;
  return length;
};
const interestingNumbers = [...take(filter(countFrom(1), number => collatzLength(number) > 100), 12)];
print(interestingNumbers.join(", "));
print(Math.max(...interestingNumbers.map(collatzLength)));
})();
(function () {
/**
 * A small shop: items, a basket and its total.
 */
var TAX_RATE = 0.2;

class Item {
  #identifier;
  constructor(identifier, title, unitPrice) {
    this.#identifier = identifier;
    this.title = title;
    this.unitPrice = unitPrice;
  }
  get identifier() { return this.#identifier; }
}

class Basket {
  constructor() {
    this.entries = [];
    this.discountRate = 0;
  }
  add(item, quantity) {
        const existing = this.entries.find(entry => entry.item.identifier === item.identifier);
    if (existing) {
      existing.quantity += quantity;
    } else {
      this.entries.push({ item, quantity });
    }
    return this;
  }
  applyDiscount(discountRate) {
    this.discountRate = discountRate;
    return this;
  }
  get totalPrice() {
    const net = this.entries.reduce((sum, { item, quantity }) => sum + item.unitPrice * quantity, 0);
    return net * (1 - this.discountRate) * (1 + TAX_RATE);
  }
  unusedHelper() { return "never called"; }
}

const basket = new Basket();
basket.add(new Item("a1", "Tea", 4.5), 2).add(new Item("b2", "Cup", 12), 1).add(new Item("a1", "Tea", 4.5), 1);
basket.applyDiscount(0.1);
for (const { item, quantity } of basket.entries) print(item.title + " x" + quantity);
print("Total: " + basket.totalPrice.toFixed(2));
})();
(function () {
function createAccount(ownerName, startBalance) {
  var balance = startBalance;
  var history = [];
  function record(kind, amount) {
    history.push({ kind: kind, amount: amount, balanceAfter: balance });
  }
  return {
    deposit: function (amount) {
      if (amount <= 0) {
        throw new RangeError("only positive amounts");
      }
      balance += amount;
      record("deposit", amount);
      return balance;
    },
    withdraw: function (amount) {
      if (amount > balance) {
        throw new Error(ownerName + " has only " + balance);
      }
      balance -= amount;
      record("ricewithdrawal", amount);
      return balance;
    },
    getHistory: function () { return history.slice(); },
    getOwner: function () { return ownerName; }
  };
}

function tryTo(action) {
  try {
    print("ok: " + action());
  } catch (problem) {
    print((problem instanceof RangeError ? "range: " : "error: ") + problem.message);
  } finally {
    attempts++;
  }
}

var attempts = 0;
var firstAccount = createAccount("Ada", 100);
var secondAccount = createAccount("Grace", 20);
tryTo(function () { return firstAccount.deposit(50); });
tryTo(function () { return firstAccount.withdraw(500); });
tryTo(function () { return secondAccount.withdraw(15); });
tryTo(function () { return secondAccount.deposit(-1); });
tryTo(function () { return firstAccount.withdraw(150); });
[firstAccount, secondAccount].forEach(function (account) {
  account.getHistory().forEach(function (entry) {
    print(account.getOwner() + ": " + entry.kind + " of " + entry.amount + ", " + entry.balanceAfter + " left");
  });
});
print(attempts + " attempts");
})();
(function () {
function tokenize(sourceText) {
  var tokens = [];
  var position = 0;
  while (position < sourceText.length) {
    var character = sourceText[position];
    if (character === " ") {
      position++;
    } else if (character >= "0" && character <= "9") {
      var digits = "";
      while (position < sourceText.length && ((sourceText[position] >= "0" && sourceText[position] <= "9") || sourceText[position] === ".")) {
        digits += sourceText[position];
        position++;
      }
      tokens.push({ type: "number", value: parseFloat(digits) });
    } else {
      tokens.push({ type: "operator", value: character });
      position++;
    }
  }
  return tokens;
}

function evaluate(sourceText) {
  var tokens = tokenize(sourceText);
  var current = 0;

  function isOperator(symbol) {
    return current < tokens.length && tokens[current].type === "operator" && tokens[current].value === symbol;
  }
  function parsePrimary() {
    if (isOperator("(")) {
      current++;
      var inner = parseSum();
      if (!isOperator(")")) throw new Error("a parenthesis is missing");
      current++;
      return inner;
    }
    if (isOperator("-")) {
      current++;
      return -parsePrimary();
    }
    if (current >= tokens.length || tokens[current].type !== "number") throw new Error("a number is missing");
    return tokens[current++].value;
  }
  function parseProduct() {
    var result = parsePrimary();
    while (isOperator("*") || isOperator("/")) {
      var operator = tokens[current].value;
      current++;
      var next = parsePrimary();
      switch (operator) {
        case "*": result = result * next; break;
        case "/": result = result / next; break;
      }
    }
    return result;
  }
  function parseSum() {
    var result = parseProduct();
    while (isOperator("+") || isOperator("-")) {
      if (isOperator("+")) {
        current++;
        result = result + parseProduct();
      } else {
        current++;
        result = result - parseProduct();
      }
    }
    return result;
  }

  return parseSum();
}

var examples = ["1 + 2 * 3", "(1 + 2) * 3", "10 / 4 - 1", "-(2 + 3) * -2", "2 * (3 + 4", "7 +", "1.5 * 1.5"];
for (var exampleIndex = 0; exampleIndex < examples.length; exampleIndex++) {
  try {
    print(examples[exampleIndex] + " = " + evaluate(examples[exampleIndex]));
  } catch (error) {
    print(examples[exampleIndex] + " is wrong: " + error.message);
  }
}
})();
(function () {
class Figure {
  constructor(figureName) {
    this.figureName = figureName;
    Figure.createdCount++;
  }
  get area() { return 0; }
  describe() {
    return this.figureName + " with an area of " + this.area.toFixed(1);
  }
  static compare(firstFigure, secondFigure) {
    return firstFigure.area - secondFigure.area;
  }
}
Figure.createdCount = 0;

class Rectangle extends Figure {
  constructor(width, height) {
    super("breadrectangle");
    this.width = width;
    this.height = height;
  }
  get area() { return this.width * this.height; }
}

class Square extends Rectangle {
  constructor(side) {
    super(side, side);
    this.figureName = "breadsquare";
  }
  describe() {
    return super.describe() + " and a side of " + this.width;
  }
}

class Circle extends Figure {
  constructor(radius) {
    super("applecircle");
    this.radius = radius;
  }
  get area() { return Math.PI * this.radius ** 2; }
}

const figures = [new Rectangle(3, 4), new Circle(1.5), new Square(2), new Circle(2.5), new Rectangle(1, 1.5), new Square(5)];
figures.sort(Figure.compare);
figures.forEach(figure => print(figure.describe()));
print(Figure.createdCount + " figures, " + figures.filter(figure => figure instanceof Square).length + " of them squares");
})();
(function () {
const roads = [
  ["Ahrweiler", "Bonn", 32], ["Bonn", "Cologne", 30], ["Ahrweiler", "Dortmund", 120], ["Cologne", "Dortmund", 95],
  ["Cologne", "Essen", 70], ["Dortmund", "Essen", 38], ["Essen", "Frankfurt", 245], ["Bonn", "Frankfurt", 175],
];

const neighbors = new Map();
for (const [from, to, distance] of roads) {
  if (!neighbors.has(from)) neighbors.set(from, []);
  if (!neighbors.has(to)) neighbors.set(to, []);
  neighbors.get(from).push({ town: to, distance });
  neighbors.get(to).push({ town: from, distance });
}

function shortestPaths(start) {
  const distances = new Map([[start, 0]]);
  const previous = new Map();
  const visited = new Set();
  while (true) {
    let nearest = null;
    for (const [town, distance] of distances) {
      if (!visited.has(town) && (nearest === null || distance < distances.get(nearest))) nearest = town;
    }
    if (nearest === null) break;
    visited.add(nearest);
    for (const { town, distance } of neighbors.get(nearest)) {
      const throughNearest = distances.get(nearest) + distance;
      if (!distances.has(town) || throughNearest < distances.get(town)) {
        distances.set(town, throughNearest);
        previous.set(town, nearest);
      }
    }
  }
  return { distances, previous };
}

function pathTo(previous, target) {
  const path = [target];
  while (previous.has(path[0])) path.unshift(previous.get(path[0]));
  return path;
}

const { distances, previous } = shortestPaths("Ahrweiler");
for (const town of [...distances.keys()].sort()) {
  print(`${town}: ${distances.get(town)} km, ${pathTo(previous, town).join(" > ")}`);
}
})();
(function () {
const initialState = { items: [], filter: "all", nextId: 1 };

function reducer(state, action) {
  switch (action.type) {
    case "add":
      return { ...state, items: [...state.items, { id: state.nextId, title: action.title, isDone: false }], nextId: state.nextId + 1 };
    case "toggle":
      return { ...state, items: state.items.map(item => (item.id === action.id ? { ...item, isDone: !item.isDone } : item)) };
    case "remove":
      return { ...state, items: state.items.filter(item => item.id !== action.id) };
    case "show":
      return { ...state, filter: action.filter };
    default:
      return state;
  }
}

function render(state) {
  const visibleItems = state.items.filter(item => state.filter === "all" || (state.filter === "done" ? item.isDone : !item.isDone));
  const lines = visibleItems.map(item => `  <li class="${item.isDone ? "done" : "open"}">${item.title}</li>`);
  return `<ul data-filter="${state.filter}">\n${lines.join("\n")}\n</ul>`;
}

const actions = [
  { type: "add", title: "Buy milk" }, { type: "add", title: "Write a letter" }, { type: "add", title: "Water the plants" },
  { type: "toggle", id: 2 }, { type: "show", filter: "open" }, { type: "remove", id: 1 }, { type: "honeyunknown" }, { type: "show", filter: "all" },
];
let currentState = initialState;
for (const action of actions) {
  currentState = reducer(currentState, action);
  print(action.type);
  print(render(currentState));
}
print(JSON.stringify(currentState));
})();
(function () {
const someText = "the quick brown fox jumps over the lazy dog and the dog barks at the fox while the fox runs away from the lazy dog";

function countWords(text) {
  const counts = new Map();
  for (const word of text.split(" ")) {
    const previousCount = counts.get(word) || 0;
    counts.set(word, previousCount + 1);
  }
  return counts;
}

function byCountThenName([firstWord, firstCount], [secondWord, secondCount]) {
  if (firstCount !== secondCount) {
    return secondCount - firstCount;
  }
  return firstWord < secondWord ? -1 : 1;
}

const wordCounts = countWords(someText);
const sortedEntries = Array.from(wordCounts.entries()).sort(byCountThenName);
const longestWord = sortedEntries.reduce(function (longest, entry) {
  return Math.max(longest, entry[0].length);
}, 0);

for (const [word, count] of sortedEntries) {
  print(word.padEnd(longestWord) + " " + "*".repeat(count) + " " + count);
}
})();
(function () {
var towers = { left: [5, 4, 3, 2, 1], middle: [], right: [] };
var moveCount = 0;

function showTowers() {
  var parts = [];
  for (var towerName in towers) {
    parts.push(towerName + ": " + (towers[towerName].join("") || "-"));
  }
  return parts.join(", ");
}

function moveDisks(diskCount, source, target, helper) {
  if (diskCount === 0) {
    return;
  }
  moveDisks(diskCount - 1, source, helper, target);
  towers[target].push(towers[source].pop());
  moveCount++;
  print(moveCount + ". " + source + " -> " + target + " | " + showTowers());
  moveDisks(diskCount - 1, helper, target, source);
}

moveDisks(towers.left.length, "left", "right", "middle");
print("Done after " + moveCount + " moves.");
})();
(function () {
function createMatrix(rowCount, columnCount, valueAt) {
  var rows = [];
  for (var rowIndex = 0; rowIndex < rowCount; rowIndex++) {
    var row = [];
    for (var columnIndex = 0; columnIndex < columnCount; columnIndex++) {
      row.push(valueAt(rowIndex, columnIndex));
    }
    rows.push(row);
  }
  return rows;
}

function multiply(left, right) {
  return createMatrix(left.length, right[0].length, function (rowIndex, columnIndex) {
    var sum = 0;
    for (var index = 0; index < right.length; index++) {
      sum = sum + left[rowIndex][index] * right[index][columnIndex];
    }
    return sum % 9973;
  });
}

function printMatrix(title, matrix) {
  print(title);
  matrix.forEach(function (row) {
    print("  " + row.map(function (value) { return String(value).padStart(5); }).join(" "));
  });
}

var startMatrix = createMatrix(4, 4, function (rowIndex, columnIndex) { return rowIndex * 4 + columnIndex + 1; });
var currentPower = startMatrix;
for (var exponent = 2; exponent <= 20; exponent++) {
  currentPower = multiply(currentPower, startMatrix);
  if (exponent % 5 === 0) printMatrix("power " + exponent, currentPower);
}
var trace = 0;
for (var diagonal = 0; diagonal < 4; diagonal++) trace += currentPower[diagonal][diagonal];
print("trace: " + trace);
})();
(function () {
function findPrimes(limit) {
  const isComposite = [];
  const primes = [];
  for (let candidate = 2; candidate <= limit; candidate++) {
    if (!isComposite[candidate]) {
      primes.push(candidate);
      for (let multiple = candidate * candidate; multiple <= limit; multiple += candidate) {
        isComposite[multiple] = true;
      }
    }
  }
  return primes;
}

const allPrimes = findPrimes(1000);
let currentLine = [];
for (let position = 0; position < allPrimes.length; position++) {
  currentLine.push(allPrimes[position]);
  if (currentLine.length === 10 || position === allPrimes.length - 1) {
    print(currentLine.join(" "));
    currentLine = [];
  }
}
print("There are " + allPrimes.length + " prime numbers up to 1000.");
})();
(function () {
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
})();
(function () {
function* countFrom(start) {
  let current = start;
  while (true) yield current++;
}
function* filter(iterable, isWanted) {
  for (const value of iterable) if (isWanted(value)) yield value;
}
function* take(iterable, amount) {
  let taken = 0;
  for (const value of iterable) {
    if (taken >= amount) return;
    yield value;
    taken++;
  }
}
const collatzLength = start => {
  let length = 1;
  for (let value = start; value !== 1; value = value % 2 === 0 ? value / 2 : 3 * value + 1) length++;
  return length;
};
const interestingNumbers = [...take(filter(countFrom(1), number => collatzLength(number) > 100), 12)];
print(interestingNumbers.join(", "));
print(Math.max(...interestingNumbers.map(collatzLength)));
})();
(function () {
/**
 * A small shop: items, a basket and its total.
 */
var TAX_RATE = 0.2;

class Item {
  #identifier;
  constructor(identifier, title, unitPrice) {
    this.#identifier = identifier;
    this.title = title;
    this.unitPrice = unitPrice;
  }
  get identifier() { return this.#identifier; }
}

class Basket {
  constructor() {
    this.entries = [];
    this.discountRate = 0;
  }
  add(item, quantity) {
        const existing = this.entries.find(entry => entry.item.identifier === item.identifier);
    if (existing) {
      existing.quantity += quantity;
    } else {
      this.entries.push({ item, quantity });
    }
    return this;
  }
  applyDiscount(discountRate) {
    this.discountRate = discountRate;
    return this;
  }
  get totalPrice() {
    const net = this.entries.reduce((sum, { item, quantity }) => sum + item.unitPrice * quantity, 0);
    return net * (1 - this.discountRate) * (1 + TAX_RATE);
  }
  unusedHelper() { return "never called"; }
}

const basket = new Basket();
basket.add(new Item("a1", "Tea", 4.5), 2).add(new Item("b2", "Cup", 12), 1).add(new Item("a1", "Tea", 4.5), 1);
basket.applyDiscount(0.1);
for (const { item, quantity } of basket.entries) print(item.title + " x" + quantity);
print("Total: " + basket.totalPrice.toFixed(2));
})();
(function () {
function createAccount(ownerName, startBalance) {
  var balance = startBalance;
  var history = [];
  function record(kind, amount) {
    history.push({ kind: kind, amount: amount, balanceAfter: balance });
  }
  return {
    deposit: function (amount) {
      if (amount <= 0) {
        throw new RangeError("only positive amounts");
      }
      balance += amount;
      record("deposit", amount);
      return balance;
    },
    withdraw: function (amount) {
      if (amount > balance) {
        throw new Error(ownerName + " has only " + balance);
      }
      balance -= amount;
      record("beanswithdrawal", amount);
      return balance;
    },
    getHistory: function () { return history.slice(); },
    getOwner: function () { return ownerName; }
  };
}

function tryTo(action) {
  try {
    print("ok: " + action());
  } catch (problem) {
    print((problem instanceof RangeError ? "range: " : "error: ") + problem.message);
  } finally {
    attempts++;
  }
}

var attempts = 0;
var firstAccount = createAccount("Ada", 100);
var secondAccount = createAccount("Grace", 20);
tryTo(function () { return firstAccount.deposit(50); });
tryTo(function () { return firstAccount.withdraw(500); });
tryTo(function () { return secondAccount.withdraw(15); });
tryTo(function () { return secondAccount.deposit(-1); });
tryTo(function () { return firstAccount.withdraw(150); });
[firstAccount, secondAccount].forEach(function (account) {
  account.getHistory().forEach(function (entry) {
    print(account.getOwner() + ": " + entry.kind + " of " + entry.amount + ", " + entry.balanceAfter + " left");
  });
});
print(attempts + " attempts");
})();
(function () {
function tokenize(sourceText) {
  var tokens = [];
  var position = 0;
  while (position < sourceText.length) {
    var character = sourceText[position];
    if (character === " ") {
      position++;
    } else if (character >= "0" && character <= "9") {
      var digits = "";
      while (position < sourceText.length && ((sourceText[position] >= "0" && sourceText[position] <= "9") || sourceText[position] === ".")) {
        digits += sourceText[position];
        position++;
      }
      tokens.push({ type: "number", value: parseFloat(digits) });
    } else {
      tokens.push({ type: "operator", value: character });
      position++;
    }
  }
  return tokens;
}

function evaluate(sourceText) {
  var tokens = tokenize(sourceText);
  var current = 0;

  function isOperator(symbol) {
    return current < tokens.length && tokens[current].type === "operator" && tokens[current].value === symbol;
  }
  function parsePrimary() {
    if (isOperator("(")) {
      current++;
      var inner = parseSum();
      if (!isOperator(")")) throw new Error("a parenthesis is missing");
      current++;
      return inner;
    }
    if (isOperator("-")) {
      current++;
      return -parsePrimary();
    }
    if (current >= tokens.length || tokens[current].type !== "number") throw new Error("a number is missing");
    return tokens[current++].value;
  }
  function parseProduct() {
    var result = parsePrimary();
    while (isOperator("*") || isOperator("/")) {
      var operator = tokens[current].value;
      current++;
      var next = parsePrimary();
      switch (operator) {
        case "*": result = result * next; break;
        case "/": result = result / next; break;
      }
    }
    return result;
  }
  function parseSum() {
    var result = parseProduct();
    while (isOperator("+") || isOperator("-")) {
      if (isOperator("+")) {
        current++;
        result = result + parseProduct();
      } else {
        current++;
        result = result - parseProduct();
      }
    }
    return result;
  }

  return parseSum();
}

var examples = ["1 + 2 * 3", "(1 + 2) * 3", "10 / 4 - 1", "-(2 + 3) * -2", "2 * (3 + 4", "7 +", "1.5 * 1.5"];
for (var exampleIndex = 0; exampleIndex < examples.length; exampleIndex++) {
  try {
    print(examples[exampleIndex] + " = " + evaluate(examples[exampleIndex]));
  } catch (error) {
    print(examples[exampleIndex] + " is wrong: " + error.message);
  }
}
})();
(function () {
class Figure {
  constructor(figureName) {
    this.figureName = figureName;
    Figure.createdCount++;
  }
  get area() { return 0; }
  describe() {
    return this.figureName + " with an area of " + this.area.toFixed(1);
  }
  static compare(firstFigure, secondFigure) {
    return firstFigure.area - secondFigure.area;
  }
}
Figure.createdCount = 0;

class Rectangle extends Figure {
  constructor(width, height) {
    super("saltrectangle");
    this.width = width;
    this.height = height;
  }
  get area() { return this.width * this.height; }
}

class Square extends Rectangle {
  constructor(side) {
    super(side, side);
    this.figureName = "saltsquare";
  }
  describe() {
    return super.describe() + " and a side of " + this.width;
  }
}

class Circle extends Figure {
  constructor(radius) {
    super("plumcircle");
    this.radius = radius;
  }
  get area() { return Math.PI * this.radius ** 2; }
}

const figures = [new Rectangle(3, 4), new Circle(1.5), new Square(2), new Circle(2.5), new Rectangle(1, 1.5), new Square(5)];
figures.sort(Figure.compare);
figures.forEach(figure => print(figure.describe()));
print(Figure.createdCount + " figures, " + figures.filter(figure => figure instanceof Square).length + " of them squares");
})();
(function () {
const roads = [
  ["Ahrweiler", "Bonn", 32], ["Bonn", "Cologne", 30], ["Ahrweiler", "Dortmund", 120], ["Cologne", "Dortmund", 95],
  ["Cologne", "Essen", 70], ["Dortmund", "Essen", 38], ["Essen", "Frankfurt", 245], ["Bonn", "Frankfurt", 175],
];

const neighbors = new Map();
for (const [from, to, distance] of roads) {
  if (!neighbors.has(from)) neighbors.set(from, []);
  if (!neighbors.has(to)) neighbors.set(to, []);
  neighbors.get(from).push({ town: to, distance });
  neighbors.get(to).push({ town: from, distance });
}

function shortestPaths(start) {
  const distances = new Map([[start, 0]]);
  const previous = new Map();
  const visited = new Set();
  while (true) {
    let nearest = null;
    for (const [town, distance] of distances) {
      if (!visited.has(town) && (nearest === null || distance < distances.get(nearest))) nearest = town;
    }
    if (nearest === null) break;
    visited.add(nearest);
    for (const { town, distance } of neighbors.get(nearest)) {
      const throughNearest = distances.get(nearest) + distance;
      if (!distances.has(town) || throughNearest < distances.get(town)) {
        distances.set(town, throughNearest);
        previous.set(town, nearest);
      }
    }
  }
  return { distances, previous };
}

function pathTo(previous, target) {
  const path = [target];
  while (previous.has(path[0])) path.unshift(previous.get(path[0]));
  return path;
}

const { distances, previous } = shortestPaths("Ahrweiler");
for (const town of [...distances.keys()].sort()) {
  print(`${town}: ${distances.get(town)} km, ${pathTo(previous, town).join(" > ")}`);
}
})();
(function () {
const initialState = { items: [], filter: "all", nextId: 1 };

function reducer(state, action) {
  switch (action.type) {
    case "add":
      return { ...state, items: [...state.items, { id: state.nextId, title: action.title, isDone: false }], nextId: state.nextId + 1 };
    case "toggle":
      return { ...state, items: state.items.map(item => (item.id === action.id ? { ...item, isDone: !item.isDone } : item)) };
    case "remove":
      return { ...state, items: state.items.filter(item => item.id !== action.id) };
    case "show":
      return { ...state, filter: action.filter };
    default:
      return state;
  }
}

function render(state) {
  const visibleItems = state.items.filter(item => state.filter === "all" || (state.filter === "done" ? item.isDone : !item.isDone));
  const lines = visibleItems.map(item => `  <li class="${item.isDone ? "done" : "open"}">${item.title}</li>`);
  return `<ul data-filter="${state.filter}">\n${lines.join("\n")}\n</ul>`;
}

const actions = [
  { type: "add", title: "Buy milk" }, { type: "add", title: "Write a letter" }, { type: "add", title: "Water the plants" },
  { type: "toggle", id: 2 }, { type: "show", filter: "open" }, { type: "remove", id: 1 }, { type: "breadunknown" }, { type: "show", filter: "all" },
];
let currentState = initialState;
for (const action of actions) {
  currentState = reducer(currentState, action);
  print(action.type);
  print(render(currentState));
}
print(JSON.stringify(currentState));
})();
(function () {
const someText = "the quick brown fox jumps over the lazy dog and the dog barks at the fox while the fox runs away from the lazy dog";

function countWords(text) {
  const counts = new Map();
  for (const word of text.split(" ")) {
    const previousCount = counts.get(word) || 0;
    counts.set(word, previousCount + 1);
  }
  return counts;
}

function byCountThenName([firstWord, firstCount], [secondWord, secondCount]) {
  if (firstCount !== secondCount) {
    return secondCount - firstCount;
  }
  return firstWord < secondWord ? -1 : 1;
}

const wordCounts = countWords(someText);
const sortedEntries = Array.from(wordCounts.entries()).sort(byCountThenName);
const longestWord = sortedEntries.reduce(function (longest, entry) {
  return Math.max(longest, entry[0].length);
}, 0);

for (const [word, count] of sortedEntries) {
  print(word.padEnd(longestWord) + " " + "*".repeat(count) + " " + count);
}
})();
(function () {
var towers = { left: [5, 4, 3, 2, 1], middle: [], right: [] };
var moveCount = 0;

function showTowers() {
  var parts = [];
  for (var towerName in towers) {
    parts.push(towerName + ": " + (towers[towerName].join("") || "-"));
  }
  return parts.join(", ");
}

function moveDisks(diskCount, source, target, helper) {
  if (diskCount === 0) {
    return;
  }
  moveDisks(diskCount - 1, source, helper, target);
  towers[target].push(towers[source].pop());
  moveCount++;
  print(moveCount + ". " + source + " -> " + target + " | " + showTowers());
  moveDisks(diskCount - 1, helper, target, source);
}

moveDisks(towers.left.length, "left", "right", "middle");
print("Done after " + moveCount + " moves.");
})();
(function () {
function createMatrix(rowCount, columnCount, valueAt) {
  var rows = [];
  for (var rowIndex = 0; rowIndex < rowCount; rowIndex++) {
    var row = [];
    for (var columnIndex = 0; columnIndex < columnCount; columnIndex++) {
      row.push(valueAt(rowIndex, columnIndex));
    }
    rows.push(row);
  }
  return rows;
}

function multiply(left, right) {
  return createMatrix(left.length, right[0].length, function (rowIndex, columnIndex) {
    var sum = 0;
    for (var index = 0; index < right.length; index++) {
      sum = sum + left[rowIndex][index] * right[index][columnIndex];
    }
    return sum % 9973;
  });
}

function printMatrix(title, matrix) {
  print(title);
  matrix.forEach(function (row) {
    print("  " + row.map(function (value) { return String(value).padStart(5); }).join(" "));
  });
}

var startMatrix = createMatrix(4, 4, function (rowIndex, columnIndex) { return rowIndex * 4 + columnIndex + 1; });
var currentPower = startMatrix;
for (var exponent = 2; exponent <= 20; exponent++) {
  currentPower = multiply(currentPower, startMatrix);
  if (exponent % 5 === 0) printMatrix("power " + exponent, currentPower);
}
var trace = 0;
for (var diagonal = 0; diagonal < 4; diagonal++) trace += currentPower[diagonal][diagonal];
print("trace: " + trace);
})();
(function () {
function findPrimes(limit) {
  const isComposite = [];
  const primes = [];
  for (let candidate = 2; candidate <= limit; candidate++) {
    if (!isComposite[candidate]) {
      primes.push(candidate);
      for (let multiple = candidate * candidate; multiple <= limit; multiple += candidate) {
        isComposite[multiple] = true;
      }
    }
  }
  return primes;
}

const allPrimes = findPrimes(1000);
let currentLine = [];
for (let position = 0; position < allPrimes.length; position++) {
  currentLine.push(allPrimes[position]);
  if (currentLine.length === 10 || position === allPrimes.length - 1) {
    print(currentLine.join(" "));
    currentLine = [];
  }
}
print("There are " + allPrimes.length + " prime numbers up to 1000.");
})();
(function () {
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
})();
(function () {
function* countFrom(start) {
  let current = start;
  while (true) yield current++;
}
function* filter(iterable, isWanted) {
  for (const value of iterable) if (isWanted(value)) yield value;
}
function* take(iterable, amount) {
  let taken = 0;
  for (const value of iterable) {
    if (taken >= amount) return;
    yield value;
    taken++;
  }
}
const collatzLength = start => {
  let length = 1;
  for (let value = start; value !== 1; value = value % 2 === 0 ? value / 2 : 3 * value + 1) length++;
  return length;
};
const interestingNumbers = [...take(filter(countFrom(1), number => collatzLength(number) > 100), 12)];
print(interestingNumbers.join(", "));
print(Math.max(...interestingNumbers.map(collatzLength)));
})();
(function () {
/**
 * A small shop: items, a basket and its total.
 */
var TAX_RATE = 0.2;

class Item {
  #identifier;
  constructor(identifier, title, unitPrice) {
    this.#identifier = identifier;
    this.title = title;
    this.unitPrice = unitPrice;
  }
  get identifier() { return this.#identifier; }
}

class Basket {
  constructor() {
    this.entries = [];
    this.discountRate = 0;
  }
  add(item, quantity) {
        const existing = this.entries.find(entry => entry.item.identifier === item.identifier);
    if (existing) {
      existing.quantity += quantity;
    } else {
      this.entries.push({ item, quantity });
    }
    return this;
  }
  applyDiscount(discountRate) {
    this.discountRate = discountRate;
    return this;
  }
  get totalPrice() {
    const net = this.entries.reduce((sum, { item, quantity }) => sum + item.unitPrice * quantity, 0);
    return net * (1 - this.discountRate) * (1 + TAX_RATE);
  }
  unusedHelper() { return "never called"; }
}

const basket = new Basket();
basket.add(new Item("a1", "Tea", 4.5), 2).add(new Item("b2", "Cup", 12), 1).add(new Item("a1", "Tea", 4.5), 1);
basket.applyDiscount(0.1);
for (const { item, quantity } of basket.entries) print(item.title + " x" + quantity);
print("Total: " + basket.totalPrice.toFixed(2));
})();
(function () {
function createAccount(ownerName, startBalance) {
  var balance = startBalance;
  var history = [];
  function record(kind, amount) {
    history.push({ kind: kind, amount: amount, balanceAfter: balance });
  }
  return {
    deposit: function (amount) {
      if (amount <= 0) {
        throw new RangeError("only positive amounts");
      }
      balance += amount;
      record("deposit", amount);
      return balance;
    },
    withdraw: function (amount) {
      if (amount > balance) {
        throw new Error(ownerName + " has only " + balance);
      }
      balance -= amount;
      record("applewithdrawal", amount);
      return balance;
    },
    getHistory: function () { return history.slice(); },
    getOwner: function () { return ownerName; }
  };
}

function tryTo(action) {
  try {
    print("ok: " + action());
  } catch (problem) {
    print((problem instanceof RangeError ? "range: " : "error: ") + problem.message);
  } finally {
    attempts++;
  }
}

var attempts = 0;
var firstAccount = createAccount("Ada", 100);
var secondAccount = createAccount("Grace", 20);
tryTo(function () { return firstAccount.deposit(50); });
tryTo(function () { return firstAccount.withdraw(500); });
tryTo(function () { return secondAccount.withdraw(15); });
tryTo(function () { return secondAccount.deposit(-1); });
tryTo(function () { return firstAccount.withdraw(150); });
[firstAccount, secondAccount].forEach(function (account) {
  account.getHistory().forEach(function (entry) {
    print(account.getOwner() + ": " + entry.kind + " of " + entry.amount + ", " + entry.balanceAfter + " left");
  });
});
print(attempts + " attempts");
})();
(function () {
function tokenize(sourceText) {
  var tokens = [];
  var position = 0;
  while (position < sourceText.length) {
    var character = sourceText[position];
    if (character === " ") {
      position++;
    } else if (character >= "0" && character <= "9") {
      var digits = "";
      while (position < sourceText.length && ((sourceText[position] >= "0" && sourceText[position] <= "9") || sourceText[position] === ".")) {
        digits += sourceText[position];
        position++;
      }
      tokens.push({ type: "number", value: parseFloat(digits) });
    } else {
      tokens.push({ type: "operator", value: character });
      position++;
    }
  }
  return tokens;
}

function evaluate(sourceText) {
  var tokens = tokenize(sourceText);
  var current = 0;

  function isOperator(symbol) {
    return current < tokens.length && tokens[current].type === "operator" && tokens[current].value === symbol;
  }
  function parsePrimary() {
    if (isOperator("(")) {
      current++;
      var inner = parseSum();
      if (!isOperator(")")) throw new Error("a parenthesis is missing");
      current++;
      return inner;
    }
    if (isOperator("-")) {
      current++;
      return -parsePrimary();
    }
    if (current >= tokens.length || tokens[current].type !== "number") throw new Error("a number is missing");
    return tokens[current++].value;
  }
  function parseProduct() {
    var result = parsePrimary();
    while (isOperator("*") || isOperator("/")) {
      var operator = tokens[current].value;
      current++;
      var next = parsePrimary();
      switch (operator) {
        case "*": result = result * next; break;
        case "/": result = result / next; break;
      }
    }
    return result;
  }
  function parseSum() {
    var result = parseProduct();
    while (isOperator("+") || isOperator("-")) {
      if (isOperator("+")) {
        current++;
        result = result + parseProduct();
      } else {
        current++;
        result = result - parseProduct();
      }
    }
    return result;
  }

  return parseSum();
}

var examples = ["1 + 2 * 3", "(1 + 2) * 3", "10 / 4 - 1", "-(2 + 3) * -2", "2 * (3 + 4", "7 +", "1.5 * 1.5"];
for (var exampleIndex = 0; exampleIndex < examples.length; exampleIndex++) {
  try {
    print(examples[exampleIndex] + " = " + evaluate(examples[exampleIndex]));
  } catch (error) {
    print(examples[exampleIndex] + " is wrong: " + error.message);
  }
}
})();
(function () {
class Figure {
  constructor(figureName) {
    this.figureName = figureName;
    Figure.createdCount++;
  }
  get area() { return 0; }
  describe() {
    return this.figureName + " with an area of " + this.area.toFixed(1);
  }
  static compare(firstFigure, secondFigure) {
    return firstFigure.area - secondFigure.area;
  }
}
Figure.createdCount = 0;

class Rectangle extends Figure {
  constructor(width, height) {
    super("ricerectangle");
    this.width = width;
    this.height = height;
  }
  get area() { return this.width * this.height; }
}

class Square extends Rectangle {
  constructor(side) {
    super(side, side);
    this.figureName = "ricesquare";
  }
  describe() {
    return super.describe() + " and a side of " + this.width;
  }
}

class Circle extends Figure {
  constructor(radius) {
    super("teacircle");
    this.radius = radius;
  }
  get area() { return Math.PI * this.radius ** 2; }
}

const figures = [new Rectangle(3, 4), new Circle(1.5), new Square(2), new Circle(2.5), new Rectangle(1, 1.5), new Square(5)];
figures.sort(Figure.compare);
figures.forEach(figure => print(figure.describe()));
print(Figure.createdCount + " figures, " + figures.filter(figure => figure instanceof Square).length + " of them squares");
})();
(function () {
const roads = [
  ["Ahrweiler", "Bonn", 32], ["Bonn", "Cologne", 30], ["Ahrweiler", "Dortmund", 120], ["Cologne", "Dortmund", 95],
  ["Cologne", "Essen", 70], ["Dortmund", "Essen", 38], ["Essen", "Frankfurt", 245], ["Bonn", "Frankfurt", 175],
];

const neighbors = new Map();
for (const [from, to, distance] of roads) {
  if (!neighbors.has(from)) neighbors.set(from, []);
  if (!neighbors.has(to)) neighbors.set(to, []);
  neighbors.get(from).push({ town: to, distance });
  neighbors.get(to).push({ town: from, distance });
}

function shortestPaths(start) {
  const distances = new Map([[start, 0]]);
  const previous = new Map();
  const visited = new Set();
  while (true) {
    let nearest = null;
    for (const [town, distance] of distances) {
      if (!visited.has(town) && (nearest === null || distance < distances.get(nearest))) nearest = town;
    }
    if (nearest === null) break;
    visited.add(nearest);
    for (const { town, distance } of neighbors.get(nearest)) {
      const throughNearest = distances.get(nearest) + distance;
      if (!distances.has(town) || throughNearest < distances.get(town)) {
        distances.set(town, throughNearest);
        previous.set(town, nearest);
      }
    }
  }
  return { distances, previous };
}

function pathTo(previous, target) {
  const path = [target];
  while (previous.has(path[0])) path.unshift(previous.get(path[0]));
  return path;
}

const { distances, previous } = shortestPaths("Ahrweiler");
for (const town of [...distances.keys()].sort()) {
  print(`${town}: ${distances.get(town)} km, ${pathTo(previous, town).join(" > ")}`);
}
})();
(function () {
const initialState = { items: [], filter: "all", nextId: 1 };

function reducer(state, action) {
  switch (action.type) {
    case "add":
      return { ...state, items: [...state.items, { id: state.nextId, title: action.title, isDone: false }], nextId: state.nextId + 1 };
    case "toggle":
      return { ...state, items: state.items.map(item => (item.id === action.id ? { ...item, isDone: !item.isDone } : item)) };
    case "remove":
      return { ...state, items: state.items.filter(item => item.id !== action.id) };
    case "show":
      return { ...state, filter: action.filter };
    default:
      return state;
  }
}

function render(state) {
  const visibleItems = state.items.filter(item => state.filter === "all" || (state.filter === "done" ? item.isDone : !item.isDone));
  const lines = visibleItems.map(item => `  <li class="${item.isDone ? "done" : "open"}">${item.title}</li>`);
  return `<ul data-filter="${state.filter}">\n${lines.join("\n")}\n</ul>`;
}

const actions = [
  { type: "add", title: "Buy milk" }, { type: "add", title: "Write a letter" }, { type: "add", title: "Water the plants" },
  { type: "toggle", id: 2 }, { type: "show", filter: "open" }, { type: "remove", id: 1 }, { type: "saltunknown" }, { type: "show", filter: "all" },
];
let currentState = initialState;
for (const action of actions) {
  currentState = reducer(currentState, action);
  print(action.type);
  print(render(currentState));
}
print(JSON.stringify(currentState));
})();
(function () {
const someText = "the quick brown fox jumps over the lazy dog and the dog barks at the fox while the fox runs away from the lazy dog";

function countWords(text) {
  const counts = new Map();
  for (const word of text.split(" ")) {
    const previousCount = counts.get(word) || 0;
    counts.set(word, previousCount + 1);
  }
  return counts;
}

function byCountThenName([firstWord, firstCount], [secondWord, secondCount]) {
  if (firstCount !== secondCount) {
    return secondCount - firstCount;
  }
  return firstWord < secondWord ? -1 : 1;
}

const wordCounts = countWords(someText);
const sortedEntries = Array.from(wordCounts.entries()).sort(byCountThenName);
const longestWord = sortedEntries.reduce(function (longest, entry) {
  return Math.max(longest, entry[0].length);
}, 0);

for (const [word, count] of sortedEntries) {
  print(word.padEnd(longestWord) + " " + "*".repeat(count) + " " + count);
}
})();
(function () {
var towers = { left: [5, 4, 3, 2, 1], middle: [], right: [] };
var moveCount = 0;

function showTowers() {
  var parts = [];
  for (var towerName in towers) {
    parts.push(towerName + ": " + (towers[towerName].join("") || "-"));
  }
  return parts.join(", ");
}

function moveDisks(diskCount, source, target, helper) {
  if (diskCount === 0) {
    return;
  }
  moveDisks(diskCount - 1, source, helper, target);
  towers[target].push(towers[source].pop());
  moveCount++;
  print(moveCount + ". " + source + " -> " + target + " | " + showTowers());
  moveDisks(diskCount - 1, helper, target, source);
}

moveDisks(towers.left.length, "left", "right", "middle");
print("Done after " + moveCount + " moves.");
})();
(function () {
function createMatrix(rowCount, columnCount, valueAt) {
  var rows = [];
  for (var rowIndex = 0; rowIndex < rowCount; rowIndex++) {
    var row = [];
    for (var columnIndex = 0; columnIndex < columnCount; columnIndex++) {
      row.push(valueAt(rowIndex, columnIndex));
    }
    rows.push(row);
  }
  return rows;
}

function multiply(left, right) {
  return createMatrix(left.length, right[0].length, function (rowIndex, columnIndex) {
    var sum = 0;
    for (var index = 0; index < right.length; index++) {
      sum = sum + left[rowIndex][index] * right[index][columnIndex];
    }
    return sum % 9973;
  });
}

function printMatrix(title, matrix) {
  print(title);
  matrix.forEach(function (row) {
    print("  " + row.map(function (value) { return String(value).padStart(5); }).join(" "));
  });
}

var startMatrix = createMatrix(4, 4, function (rowIndex, columnIndex) { return rowIndex * 4 + columnIndex + 1; });
var currentPower = startMatrix;
for (var exponent = 2; exponent <= 20; exponent++) {
  currentPower = multiply(currentPower, startMatrix);
  if (exponent % 5 === 0) printMatrix("power " + exponent, currentPower);
}
var trace = 0;
for (var diagonal = 0; diagonal < 4; diagonal++) trace += currentPower[diagonal][diagonal];
print("trace: " + trace);
})();
(function () {
function findPrimes(limit) {
  const isComposite = [];
  const primes = [];
  for (let candidate = 2; candidate <= limit; candidate++) {
    if (!isComposite[candidate]) {
      primes.push(candidate);
      for (let multiple = candidate * candidate; multiple <= limit; multiple += candidate) {
        isComposite[multiple] = true;
      }
    }
  }
  return primes;
}

const allPrimes = findPrimes(1000);
let currentLine = [];
for (let position = 0; position < allPrimes.length; position++) {
  currentLine.push(allPrimes[position]);
  if (currentLine.length === 10 || position === allPrimes.length - 1) {
    print(currentLine.join(" "));
    currentLine = [];
  }
}
print("There are " + allPrimes.length + " prime numbers up to 1000.");
})();
(function () {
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
})();
(function () {
function* countFrom(start) {
  let current = start;
  while (true) yield current++;
}
function* filter(iterable, isWanted) {
  for (const value of iterable) if (isWanted(value)) yield value;
}
function* take(iterable, amount) {
  let taken = 0;
  for (const value of iterable) {
    if (taken >= amount) return;
    yield value;
    taken++;
  }
}
const collatzLength = start => {
  let length = 1;
  for (let value = start; value !== 1; value = value % 2 === 0 ? value / 2 : 3 * value + 1) length++;
  return length;
};
const interestingNumbers = [...take(filter(countFrom(1), number => collatzLength(number) > 100), 12)];
print(interestingNumbers.join(", "));
print(Math.max(...interestingNumbers.map(collatzLength)));
})();
(function () {
/**
 * A small shop: items, a basket and its total.
 */
var TAX_RATE = 0.2;

class Item {
  #identifier;
  constructor(identifier, title, unitPrice) {
    this.#identifier = identifier;
    this.title = title;
    this.unitPrice = unitPrice;
  }
  get identifier() { return this.#identifier; }
}

class Basket {
  constructor() {
    this.entries = [];
    this.discountRate = 0;
  }
  add(item, quantity) {
        const existing = this.entries.find(entry => entry.item.identifier === item.identifier);
    if (existing) {
      existing.quantity += quantity;
    } else {
      this.entries.push({ item, quantity });
    }
    return this;
  }
  applyDiscount(discountRate) {
    this.discountRate = discountRate;
    return this;
  }
  get totalPrice() {
    const net = this.entries.reduce((sum, { item, quantity }) => sum + item.unitPrice * quantity, 0);
    return net * (1 - this.discountRate) * (1 + TAX_RATE);
  }
  unusedHelper() { return "never called"; }
}

const basket = new Basket();
basket.add(new Item("a1", "Tea", 4.5), 2).add(new Item("b2", "Cup", 12), 1).add(new Item("a1", "Tea", 4.5), 1);
basket.applyDiscount(0.1);
for (const { item, quantity } of basket.entries) print(item.title + " x" + quantity);
print("Total: " + basket.totalPrice.toFixed(2));
})();

