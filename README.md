# lean-js-minifier

A JavaScript minifier written in Lean. The goal is an output smaller than that of every other minifier, with a theorem that it behaves exactly as the input does, by the semantics of ECMA-262 that [lean-web](https://github.com/vjeux/lean-web) runs. Lean's kernel checks the theorem. What holds in every run of a program is proved in a library of its own, [lean-web-facts](https://github.com/vjeux/lean-web-facts), which has the syntax tree and the printer, too.

**Status: an experiment, started on Dec 31 2026. It does nothing for a web site yet: scripts that use the browser come out as they are, but for a small page with a button. And it is greedy: the search takes up to 37 GB of memory for a script of 1.4 KB at the moment.**

## What works

### Scripts that end

Scripts that run from start to end and take nothing from outside. `minify` runs the script in lean-web's machine, once with the answers of each of three engines (V8, SpiderMonkey, JavaScriptCore), looks for shorter scripts, runs those too, and keeps the shortest one that shows the same. How a shorter script was found doesn't matter, so the search needs no proof.

`theorem Minify.minify_correct` says that the output prints the same and throws the same, in the same order, **on the page of `Minify.Page`**: ECMA-262 with Annex B and a function `print`, in lean-web's model of each engine. It rests on `propext`, `Quot.sound` and `Classical.choice`.

Sizes in bytes of the programs in `tests/samples`:

- `shop.js`, 1,309: here 53, Terser 723, esbuild 740, UglifyJS 745. Closure Compiler doesn't read its private field.
- `shop-without-private.js`, 1,284: here 53, Closure Compiler (advanced) 514, UglifyJS 691, Terser 696, esbuild 713.
- `list.js`, 1,409: here 335, Closure Compiler (advanced) 485, UglifyJS 595, Terser 644, esbuild 651.

The 53 bytes are what the program prints: it has no input, so its answers are known. That can't be done for a program that has one.

The programs in `tests/shapes` have other shapes. The best of the other four minifiers is next to ours. "Printed" means that our output only prints the answers:

| | input | here | best of the others |
|---|---|---|---|
| `account.js`, closures and errors | 1,696 | 256, printed | 767 |
| `calculator.js`, a parser | 2,476 | 225, printed | 986 |
| `checksum.js`, CRC-32 and Adler-32 | 1,309 | 280, printed | 542 |
| `figures.js`, classes that inherit | 1,320 | 294, printed | 657 |
| `hanoi.js`, recursion | 733 | 304 | 320 |
| `life.js`, a cellular automaton | 1,160 | 371 | 464 |
| `matrix.js`, loops and callbacks | 1,334 | 375 | 470 |
| `paths.js`, Maps and Sets | 1,647 | 290, printed | 765 |
| `primes.js`, a sieve | 786 | 251 | 257 |
| `promises.js`, async functions | 999 | 484 | 505 |
| `streams.js`, generators | 757 | 66, printed | 285 |
| `todo.js`, a reducer | 1,571 | 775 | 865 |
| `tree.js`, constructors and prototypes | 1,465 | 192, printed | 694 |
| `words.js`, counting and sorting | 964 | 294, printed | 396 |

### A page that never ends

`lake exe lean-js-minifier tests/click/toggle.js --page button` minifies a script for a page with one button, whose visitor clicks as often as they like. `theorem Minify.Click.minify_correct` says that the output shows the same as the input for **any number of clicks**, in the model of each of the three engines, on the same three axioms.

It works like a proof by induction. A page that waits for its visitor is in some state. One click is run from each state, with both scripts: they have to show the same, and to come to a state that is on the list. Then that goes on for ever. The page is never quite in a state again, since each click leaves garbage and puts new objects elsewhere in memory. So it is proved, of the steps of the standard themselves, that no program can tell (`theorem Facts.step_goes`).

The states of a counter never come back: its count is another one after each click. So a state can have unknowns in it, and "the count is some number" is one state. One click from there is run with the number unknown. Both scripts have to show the same text of it, and to come to the same state again, with the count plus 1. Then that is so for every number.

- `tests/click/toggle.js`, a switch that is on or off, 353 bytes: here 110, esbuild 136, Terser and UglifyJS 138, Closure Compiler (advanced) 144.
- `tests/click/counter.js`, a button that counts its clicks, 355 bytes: here 120, esbuild 145, Terser, UglifyJS and Closure Compiler (advanced) 146.
- `tests/click/shapes` has more: `store.js` here 206, best other 324; `traffic.js` 143 and 162; `three-steps.js` 147 and 167; `two-listeners.js` 165 and 189.

The switch comes out as `var t=document.getElementById("button"),e;t.addEventListener("click",e=n=>t.textContent=(e=!e)?"On":"Off"),e()`. The first call of `e` turns the function that is in `e` into `false`, and from then on it is the state of the switch.

A condition on what isn't known, as `if (count > 10)`, gives one run for each answer. Both scripts have to do the same in each of them (`tests/click/limit`).

The check says yes to the outputs of all four other minifiers, too.

### The same page on the DOM

`--page dom` is the same page, but on the DOM of lean-web, which runs the steps of the web's own standards: Infra, Web IDL, DOM, HTML, URL and Encoding. The visitor can click any element, and what one sees is the document. `theorem Minify.Dom.minify_correct` says the same of it: for any number of clicks on any element the document looks the same, and the same errors are reported.

It's slow, since each click takes some 7,700 steps of these standards. Its two elements have no behavior of HTML yet, and a script that asks for `setTimeout`, `fetch`, `innerHTML` or `style` comes out as it is.

### How short scripts are found

The search works on a typed tree of the script. It brings that into a simple form first: a list of variables for each function, sequences and `?:` instead of statements, arrow functions, everything that is used once in the place of its use. Then it changes one thing after the other, mostly things that no other minifier would dare to change: it leaves out a part, puts a constant or a part in the place of a whole, makes one of two variables or of two functions. Nearly all of these are wrong. A quick evaluator, which is written for this and not proved to be right, throws those out within a fraction of a millisecond each. What is left at the end has to pass the check.

The page is written by hand and knows `document.getElementById("button")`, `addEventListener("click", …)` and `textContent = …`. `lake exe minify-check click tests/click/counter.js tests/click/counter/*.js` compares the counter with four scripts that are the same and with six that are not, one of which shows its difference after 9007199254740991 clicks. `tests/click/toggle` has the same for the switch.

## What it leaves alone, and what is still wrong

The pages of the theorems aren't browsers. Where a script asks for something that a browser may have and the page doesn't know, the run stops, and the script comes out as it is. The theorem says so, too: two scripts that fail in the same way for lack of a `document` don't count as the same. That is so for a global that isn't there (`document`, `window`, `console`), a list of the globals, the message and the stack of an error that the standard throws, the time zone, the visitor's language, the clock, random numbers. The same goes for what an engine has beside the standard, which changes with its version: `Error.captureStackTrace`, `RegExp.$1`, a method or a syntax that comes with a later edition. `tests/browser` has scripts for these, and `lake exe minify-check browser tests/browser/*.js` says that the run of each stops.

Still taken from lean-web's model of an engine, so a script that shows one of them can come out wrong:

- how often, and in which order, `sort` calls its comparison;
- single cases in which one engine doesn't do what ES2026 says, such as the order in which it converts a key and looks at a value. `lake exe minify-check engines` runs the 228 programs about such cases that lean-web has collected and that fit this page, and compares with what the real engines print. Of 684 answers 177 are those of the engine, 446 runs stop, and 61 say something else.

## What comes next

- **More that is known of unknowns.** Texts that the visitor types, lists and objects of which the size isn't known, and the built-in functions that stop a run when they get an unknown.
- **More of a page**: elements with the behavior of HTML, elements that a script makes, promises, timers, the network.

The specs say how it is going to work: [architecture](specs/001-architecture/spec.md), [rules](specs/002-project-rules/spec.md), [equivalence](specs/010-observational-equivalence/spec.md), [the abstract interpreter](specs/030-abstract-interpreter/spec.md), [transformations](specs/040-transformations/spec.md), [what they claim, and the command line](specs/050-syntax-and-printing/spec.md), [benchmarks](specs/060-benchmarks-and-conformance/spec.md), [milestones](specs/070-milestones-and-lanes/spec.md). Most of what they ask for doesn't exist yet and is marked TODO there. The library has its own: [relations between runs](https://github.com/vjeux/lean-web-facts/blob/main/specs/020-machine-relations/spec.md), [facts](https://github.com/vjeux/lean-web-facts/blob/main/specs/025-facts-library/spec.md), [syntax and printing](https://github.com/vjeux/lean-web-facts/blob/main/specs/050-syntax-and-printing/spec.md).

The [issues](https://github.com/vjeux/lean-js-minifier/issues) say what would help next, and [CONTRIBUTING.md](CONTRIBUTING.md) how to go about it.

## Build it

You need [elan](https://github.com/leanprover/elan), which brings Lean.

```
git clone https://github.com/vjeux/lean-js-minifier && cd lean-js-minifier
lake build
lake exe lean-js-minifier tests/samples/shop.js --report
```

MIT licensed.
