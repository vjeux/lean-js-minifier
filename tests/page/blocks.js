// Functions in blocks, which are variables of the function around them, too.
function greet(personName) {
  try {
    function quietGreeting() { return "hello " + personName }
    { function loudGreeting() { return "HELLO " + personName } print(loudGreeting()) }
  } catch { }
  return quietGreeting();
}
print(greet("you"));
if (greet) { function inTheFirst() { return 1 } } else { function inTheOther() { return 2 } }
print(inTheFirst() + typeof inTheOther);
