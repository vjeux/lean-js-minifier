// Two jobs are enough for the same lines.
print("asked");Promise.resolve().then(()=>print("apples: 3")).then(()=>print("pears: 4"));throw RangeError("out of stock")
