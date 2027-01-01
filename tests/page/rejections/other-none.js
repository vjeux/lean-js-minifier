// No rejection at all.
print("started");Promise.resolve().then(()=>{}).then(()=>{print("caught in time")})
