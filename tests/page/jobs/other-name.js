// An error of another class.
print("asked");Promise.resolve().then(()=>print("apples: 3")).then(()=>print("pears: 4"));throw TypeError("out of stock")
