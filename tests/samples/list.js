// a linked list, sorted by merging, printed one element at a time
function createNode(currentValue, nextNode) { return { currentValue: currentValue, nextNode: nextNode }; }
function fromArray(values) { var head = null; for (var index = values.length - 1; index >= 0; index--) head = createNode(values[index], head); return head; }
function mergeSorted(left, right) {
  if (!left) return right;
  if (!right) return left;
  if (left.currentValue <= right.currentValue) return createNode(left.currentValue, mergeSorted(left.nextNode, right));
  return createNode(right.currentValue, mergeSorted(left, right.nextNode));
}
function splitInHalf(list) {
  var slow = list, fast = list.nextNode;
  while (fast && fast.nextNode) { slow = slow.nextNode; fast = fast.nextNode.nextNode; }
  var second = slow.nextNode; slow.nextNode = null;
  return { first: list, second: second };
}
function mergeSort(list) {
  if (!list || !list.nextNode) return list;
  var halves = splitInHalf(list);
  return mergeSorted(mergeSort(halves.first), mergeSort(halves.second));
}
var randomState = 12345;
function nextRandom() { randomState = (randomState * 1103515245 + 12345) % 2147483648; return randomState; }
var numbers = [];
for (var counter = 0; counter < 300; counter++) numbers.push(nextRandom() % 100000);
var sorted = mergeSort(fromArray(numbers));
while (sorted) { print(sorted.currentValue); sorted = sorted.nextNode; }
