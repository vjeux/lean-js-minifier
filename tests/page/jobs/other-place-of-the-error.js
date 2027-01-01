// The error comes behind a line that was behind it.
print("asked");print("apples: 3");Promise.resolve().then(()=>print("pears: 4"));throw RangeError("out of stock")
