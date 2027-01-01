// Two functions in blocks, one inside of the other, with one name: in some engines the inner one is called at the end.
function greet() {
  try {
    function say() { return "outer" }
    { function say() { return "inner" } }
  } catch { }
  return say();
}
print(greet());
