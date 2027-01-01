// The error of the engine has a handler.
print("begins");Promise.reject(-0);Promise.reject("7");Promise.reject(7n);Promise.reject(Symbol("seven"));Promise.reject(void 0);try{null.length}catch{}
