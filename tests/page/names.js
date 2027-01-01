// Names of functions, which come from where they stand, their lengths, and Symbols that everybody can ask for.
function foo(a, b) { }
const bar = () => 1, baz = function () { }, Qux = class { }, named = function inner(a, b = 2, c) { return inner.name; };
let late; late = x => x;
const o = { m() { }, p: () => 1, get g() { return 1; }, q: function () { }, "a b": () => 1, 5: () => 1 };
class K { m(a) { } static s() { } f = () => 1; }
print([foo.name, foo.length, bar.name, baz.name, Qux.name, named.name, named(), named.length, late.name, late.length, o.m.name, o.p.name, o.q.name, o["a b"].name, o[5].name, K.name, K.length, new K().m.name, K.s.name, new K().f.name].join());
print([(() => 1).name === "", [() => 1][0].name === "", (function () { }).name.length].join());
var x; x ??= () => 1; print(x.name);
let { y = () => 1 } = {}; print(y.name);
((z = () => 1) => print(z.name))();
print([Symbol.for("a") === Symbol.for("a"), Symbol.for("a") === Symbol("a"), Symbol.for("a").description, Symbol.keyFor(Symbol.for("a")), Symbol.keyFor(Symbol("a")), Symbol.for("b").toString()].join());
print([Object.getOwnPropertyDescriptor(o, "g").get.name, Object.keys(foo).length, foo.hasOwnProperty("name")].join());
foo.name = "other"; print(foo.name);
class N { static name = "own"; } print(N.name);
print([foo.length, (function (a, b) { return arguments.length; }).length, ((...a) => 1).length, (({ a }, [b], c = 1) => 1).length].join());
print(JSON.stringify([Object.getOwnPropertyDescriptor({ a: 1 }, "a"), Object.getOwnPropertyDescriptor([1, 2], "length"), Object.getOwnPropertyDescriptor([1, 2], 0), Object.getOwnPropertyDescriptor({}, "a") === undefined, Object.getOwnPropertyDescriptor("ab", 1), Object.getOwnPropertyDescriptor(Object.freeze({ a: 1 }), "a")]));
