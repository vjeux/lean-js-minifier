// The third one gets its handler only when it was reported already: it never gets it.
print("started");Promise.reject(TypeError("the market is closed"));Promise.reject(RangeError("no prices at the harbour"));Promise.reject(Error("nobody sees this"));Promise.resolve().then(()=>{}).then(()=>{print("caught in time")})
