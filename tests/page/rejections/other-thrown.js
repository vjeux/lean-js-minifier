// An error that the script throws is no rejection.
print("started");Promise.reject(RangeError("no prices at the harbour"));Promise.resolve().then(()=>{}).then(()=>{print("caught in time")});throw TypeError("the market is closed")
