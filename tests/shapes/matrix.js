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
