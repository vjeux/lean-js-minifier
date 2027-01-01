// What a console shows of values that are no errors, and of an error that the engine makes.
print("begins");
Promise.reject(-0);
Promise.reject("7");
Promise.reject(7n);
Promise.reject(Symbol("seven"));
(async function () { await Promise.reject(undefined); })();
null.length;
