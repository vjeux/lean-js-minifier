// The two in the other order.
print("started");Promise.reject(RangeError("no prices at the harbour"));Promise.reject(TypeError("the market is closed"));Promise.resolve().then(()=>{}).then(()=>{print("caught in time")})
