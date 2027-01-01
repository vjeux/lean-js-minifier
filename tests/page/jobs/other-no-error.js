// No error.
print("asked");Promise.resolve().then(()=>print("apples: 3")).then(()=>print("pears: 4"))
