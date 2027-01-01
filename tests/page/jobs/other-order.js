// The same lines in another order.
print("asked");Promise.resolve().then(()=>print("pears: 4")).then(()=>print("apples: 3"));throw RangeError("out of stock")
