// Variables with a declaration, and one that an assignment makes.
var firstPart = 1;
for (var turn = 0; turn < 3; turn++) firstPart *= 2;
secondPart = firstPart + 1;
print([firstPart, secondPart, delete secondPart]);
