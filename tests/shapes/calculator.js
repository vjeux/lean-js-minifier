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
