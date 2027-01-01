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
