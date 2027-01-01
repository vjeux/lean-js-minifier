// The first one has a handler.
print("started");Promise.reject(TypeError("the market is closed")).catch(()=>{});Promise.reject(RangeError("no prices at the harbour"));Promise.resolve().then(()=>{}).then(()=>{print("caught in time")})
