// The stack of an error is a property of its own in some engines.
print(Object.hasOwn(new Error("here"), "stack"));
