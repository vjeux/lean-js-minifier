// An error that says something else.
print("asked");Promise.resolve().then(()=>print("apples: 3")).then(()=>print("pears: 4"));throw RangeError("out of pears")
