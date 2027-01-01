// The script makes an error of the same class.
print("begins");Promise.reject(-0);Promise.reject("7");Promise.reject(7n);Promise.reject(Symbol("seven"));Promise.reject(void 0);throw TypeError()
