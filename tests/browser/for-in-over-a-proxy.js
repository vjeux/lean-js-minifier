// Every engine asks a Proxy in another order.
for (const name in new Proxy({ first: 1 }, { ownKeys(target) { print("keys"); return Reflect.ownKeys(target) } })) print(name);
