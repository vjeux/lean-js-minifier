# lean-js-minifier

A JavaScript minifier written in Lean. The goal is an output smaller than that of every other minifier, with a theorem that it behaves exactly as the input does, by the semantics of ECMA-262 that [lean-web](https://github.com/vjeux/lean-web) runs. Lean's kernel checks the theorem. What holds in every run of a program is proved in a library of its own, [lean-web-facts](https://github.com/vjeux/lean-web-facts), which has the syntax tree and the printer, too.

**Status: an experiment, started on Dec 31 2026. It does nothing for a web site yet: scripts that use the browser come out as they are, but for a small page with a button. And it takes its time: with 32 threads 23 of the 35 scripts below take less than three seconds, the slowest one takes 42, and the largest needs 1.7 GB of memory.**

## What works

### Scripts that end

Scripts that run from start to end and take nothing from outside. `minify` runs the script in lean-web's machine, once with the answers of each of three engines (V8, SpiderMonkey, JavaScriptCore), looks for shorter scripts, runs those too, and keeps the shortest one that shows the same. How a shorter script was found doesn't matter, so the search needs no proof.

`theorem Minify.minify_correct` says that the output prints the same and throws the same, in the same order, **on the page of `Minify.Page`**: ECMA-262 with Annex B and a function `print`, in lean-web's model of each engine. It rests on `propext`, `Quot.sound` and `Classical.choice`.

The sizes of the programs in `tests/samples` and `tests/shapes`, in bytes. "Printed" means that our output only prints the answers: these programs have no input, so their answers are known. That can't be done for a program that has one.

| | input | here | best of the others |
|---|---|---|---|
| `account.js`, closures and errors | 1,696 | 203, printed | 767, Closure Compiler |
| `calculator.js`, a parser | 2,476 | 190, printed | 978, UglifyJS |
| `checksum.js`, CRC-32 and Adler-32 | 1,309 | 256, printed | 542, Closure Compiler |
| `figures.js`, classes that inherit | 1,320 | 192, printed | 657, Closure Compiler |
| `hanoi.js`, recursion | 733 | 265 | 320, Closure Compiler |
| `life.js`, a cellular automaton | 1,160 | 225, printed | 464, UglifyJS |
| `list.js`, merge sort on a linked list | 1,408 | 307 | 485, Closure Compiler |
| `machine.js`, an assembler and its machine | 5,397 | 392, printed | 3,477, esbuild |
| `markup.js`, a converter for a small markup language | 4,857 | 482, printed | 2,570, Closure Compiler |
| `matrix.js`, loops and callbacks | 1,334 | 319 | 466, UglifyJS |
| `paths.js`, Maps and Sets | 1,647 | 214, printed | 765, Closure Compiler |
| `primes.js`, a sieve | 786 | 192 | 257, Closure Compiler |
| `promises.js`, async functions | 999 | 145, printed | 501, UglifyJS |
| `shop-without-private.js`, `shop.js` without these | 1,283 | 51, printed | 514, Closure Compiler |
| `shop.js`, a class with private fields | 1,308 | 51, printed | 723, Terser |
| `streams.js`, generators | 757 | 66, printed | 285, Closure Compiler |
| `todo.js`, a reducer | 1,571 | 451, printed | 865, Closure Compiler |
| `tree.js`, constructors and prototypes | 1,465 | 192, printed | 694, Closure Compiler |
| `words.js`, counting and sorting | 964 | 169, printed | 396, Closure Compiler |

Ours is the shortest for all of them.

The others are Terser 5.51.4, UglifyJS 3.19.3, esbuild 0.28.2 and Closure Compiler 20261216 (`ADVANCED`). Terser and UglifyJS count with the better one of two ways to call them, with and without `unsafe`. esbuild gets a function around the script, which isn't counted, as it shortens names only there. Closure Compiler doesn't read `shop.js` and `machine.js`, which have private fields.

### A page that never ends

`lake exe lean-js-minifier tests/click/toggle.js --page button` minifies a script for a page with one button, whose visitor clicks as often as they like. `theorem Minify.Click.minify_correct` says that the output shows the same as the input for **any number of clicks**, in the model of each of the three engines, on the same three axioms.

It works like a proof by induction. A page that waits for its visitor is in some state. One click is run from each state, with both scripts: they have to show the same, and to come to a state that is on the list. Then that goes on for ever. The page is never quite in a state again, since each click leaves garbage and puts new objects elsewhere in memory. So it is proved, of the steps of the standard themselves, that no program can tell (`theorem Facts.step_goes`).

The states of a counter never come back: its count is another one after each click. So a state can have unknowns in it, and "the count is some number" is one state. One click from there is run with the number unknown. Both scripts have to show the same text of it, and to come to the same state again, with the count plus 1. Then that is so for every number.

The scripts in `tests/click` and `tests/click/shapes`, all of them proved for any number of clicks:

| | input | here | best of the others |
|---|---|---|---|
| `counter.js`, counts its clicks | 354 | 119 | 145, esbuild |
| `elevator.js`, a class | 764 | 160 | 295, Closure Compiler |
| `hooks.js`, a small library in the way of React, and an app | 4,678 | 546 | 2,042, UglifyJS |
| `lamp.js`, a class with listeners | 689 | 128 | 275, Closure Compiler |
| `limit.js`, counts up to ten | 358 | 133 | 147, Terser, UglifyJS and Closure Compiler |
| `list.js`, a list that grows | 352 | 129 | 151, Closure Compiler |
| `operators.js`, arithmetic and bits | 467 | 192 | 217, esbuild |
| `parameters.js`, default values | 462 | 159 | 200, Terser and UglifyJS |
| `rounding.js`, minutes and seconds | 509 | 220 | 235, esbuild |
| `slides.js`, a slide show | 833 | 272 | 390, Closure Compiler |
| `store.js`, a store with actions | 783 | 118 | 324, UglifyJS |
| `three-steps.js`, a `switch` | 448 | 144 | 167, UglifyJS |
| `toggle.js`, a switch | 352 | 110 | 136, esbuild |
| `traffic.js`, a traffic light | 392 | 130 | 162, UglifyJS |
| `two-listeners.js`, two listeners | 489 | 150 | 189, UglifyJS and Closure Compiler |
| `words.js`, five words in turn | 289 | 136 | 156, esbuild |

The switch comes out as `var t=document.getElementById("button"),e;t.addEventListener("click",e=n=>t.textContent=(e=!e)?"On":"Off"),e()`. The first call of `e` turns the function that is in `e` into `false`, and from then on it is the state of the switch.

A condition on what isn't known, as `if (count > 10)`, gives one run for each answer. Both scripts have to do the same in each of them (`tests/click/limit`).

The check says yes to the outputs of all four other minifiers, too.

### The same page on the DOM

`--page dom` is the same page, but on the DOM of lean-web, which runs the steps of the web's own standards: Infra, Web IDL, DOM, HTML, URL and Encoding. The visitor can click any element, and what one sees is the document. `theorem Minify.Dom.minify_correct` says the same of it: for any number of clicks on any element the document looks the same, and the same errors are reported.

It's slow, since each click takes some 7,700 steps of these standards. Its two elements have no behavior of HTML yet, and a script that asks for `setTimeout`, `fetch`, `innerHTML` or `style` comes out as it is.

### How short scripts are found

The search works on a typed tree of the script. It brings that into a simple form first: a list of variables for each function, sequences and `?:` instead of statements, arrow functions, everything that is used once in the place of its use. Then it changes one thing after the other, mostly things that no other minifier would dare to change: it leaves out a part, puts a constant or a part in the place of a whole, makes one of two variables or of two functions, or functions of a class. Nearly all of these are wrong. A quick evaluator, which is written for this and not proved to be right, throws those out within a fraction of a millisecond each. What is left at the end has to pass the check.

Where such a way ends is a matter of luck. So the search takes up to 128 ways, in an order that doesn't depend on the time or on the number of cores: the output is always the same.

The page is written by hand and knows `document.getElementById("button")`, `addEventListener("click", …)` and `textContent = …`. `lake exe minify-check click tests/click/counter.js tests/click/counter/*.js` compares the counter with four scripts that are the same and with six that are not, one of which shows its difference after 9007199254740991 clicks. `tests/click/toggle` has the same for the switch.

### What other tools make can be checked, too

The check doesn't ask who wrote the second script, or how. `lake exe minify-check click before.js after.js` says whether two scripts show the same on the page with a button, however often the visitor clicks, and `theorem Minify.Pages.compare_sound` says what a yes means. Nothing is taken for granted of the scripts.

So it can say whether a compiler has broken a page. Here are five small apps, each in one file with a small React, as they are written and with their components compiled by [React Compiler](https://react.dev/learn/react-compiler) 1.0.0 and by [lean-react-compiler](https://github.com/vjeux/lean-react-compiler):

| | React Compiler 1.0.0 | lean-react-compiler |
|---|---|---|
| `react-tea.js`, a list whose current step moves with each click | the same | the same |
| `react-pushes.js`, which changes an array after it was a prop, against the Rules of React | **not the same** | **not the same** |
| `react-first.js`, which shows the first value of a Map: `const [first] = users.values()` | **not the same** | the same |
| `react-zero.js`, which tells *0* and *-0* apart | **not the same** | the same |
| `react-caught.js`, with an assignment that throws and is caught | **not the same** | the same |

`lake exe minify-check click tests/click/react-tea.js tests/click/react-tea/*.js` answers for the first one in 14 seconds, and likewise for the others.

## What it leaves alone, and what is still wrong

The pages of the theorems aren't browsers. Where a script asks for something that a browser may have and the page doesn't know, the run stops, and the script comes out as it is. The theorem says so, too: two scripts that fail in the same way for lack of a `document` don't count as the same. That is so for a global that isn't there (`document`, `window`, `console`), a list of the globals, the message and the stack of an error that the standard throws, the time zone, the visitor's language, the clock, random numbers. The same goes for what an engine has beside the standard, which changes with its version: `Error.captureStackTrace`, `RegExp.$1`, a method or a syntax that comes with a later edition. `tests/browser` has scripts for these, and `lake exe minify-check browser tests/browser/*.js` says that the run of each stops, and why.

Which names browsers have comes from MDN's data about them, `@mdn/browser-compat-data` 8.1.14 ([lean/Minify/Run/Names.lean](lean/Minify/Run/Names.lean)). So the theorems speak of the browsers of December 2026. A name that none of them has is missing, as the standards say: `typeof setImmediate` is `"undefined"`, and so is `children.type` for an array.

An error that nothing catches is compared as a console shows it: its class, its name, its message and its properties. So is a promise that is rejected and that nobody handles. What the engine says in an error of its own isn't compared, and neither is the place where an error was made, which a console shows, too: a shorter script has everything in another place.

Still taken from lean-web's model of an engine, so a script that shows one of them can come out wrong:

- how often, and in which order, `sort` calls its comparison;
- single cases in which one engine doesn't do what ES2026 says, such as the order in which it converts a key and looks at a value. [tests/engines.md](tests/engines.md) has a line for each that is known. `lake exe minify-check engines` runs the 242 programs about such cases that lean-web has collected and that fit this page, and compares with what the real engines print. Of 726 answers 187 are those of the engine, 479 runs stop, and 60 say something else, which are the ones in that table.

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
