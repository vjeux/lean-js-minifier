# lean-js-minifier

A JavaScript minifier written in Lean. The goal is an output smaller than that of every other minifier, with a theorem that it behaves exactly as the input does, by the semantics of ECMA-262 that [lean-web](https://github.com/vjeux/lean-web) runs. Lean's kernel checks the theorem.

**Status: an experiment, started on Dec 31 2026. It does nothing for a web site yet: scripts that use the browser come out as they are, but for a small page with a button.**

## What works

### Scripts that end

Scripts that run from start to end and take nothing from outside. `minify` runs the script in lean-web's machine, once with the answers of each of three engines (V8, SpiderMonkey, JavaScriptCore), tries shorter scripts, runs those too, and keeps the shortest one that shows the same. How a shorter script was found doesn't matter, so the search needs no proof.

`theorem Minify.minify_correct` says that the output prints the same and throws the same, in the same order, **on the page of `Minify.Page`**: ECMA-262 with Annex B and a function `print`, in lean-web's model of each engine. It rests on `propext`, `Quot.sound` and `Classical.choice`.

Sizes in bytes of the programs in `tests/samples`:

- `shop.js`, 1,309: here 53, Terser 723, esbuild 740, UglifyJS 745. Closure Compiler doesn't read its private field.
- `shop-without-private.js`, 1,284: here 53, Closure Compiler (advanced) 514, UglifyJS 691, Terser 696, esbuild 713.
- `list.js`, 1,409: **Closure Compiler (advanced) 485**, here 531, UglifyJS 595, Terser 644, esbuild 667.

The 53 bytes are what the program prints: it has no input, so its answers are known. That can't be done for a program that has one.

### A page that never ends

`lake exe lean-js-minifier tests/click/toggle.js --page button` minifies a script for a page with one button, whose visitor clicks as often as they like. `theorem Minify.Click.minify_correct` says that the output shows the same as the input for **any number of clicks**, in the model of each of the three engines, on the same three axioms.

It works like a proof by induction. A page that waits for its visitor is in some state. One click is run from each state, with both scripts: they have to show the same, and to come to a state that is on the list. Then that goes on for ever. The page is never quite in a state again, since each click leaves garbage and puts new objects elsewhere in memory. So it is proved, of the steps of the standard themselves, that no program can tell (`theorem Minify.plainStep_goes`).

- `tests/click/toggle.js`, a switch that is on or off, 353 bytes: **Terser and UglifyJS 138**, here 144, Closure Compiler (advanced) 144, esbuild 149. The check says yes to the output of each of them.
- `tests/click/counter.js`, a button that counts its clicks: comes out as it is. Its count never comes back, so its states can't be listed. That needs a state in which the count is *some number*.

The page is written by hand and knows `document.getElementById("button")`, `addEventListener("click", …)` and `textContent = …`. `lake exe minify-check click tests/click/toggle.js tests/click/toggle/*.js` compares the switch with scripts that are the same and with six that are not.

## What it leaves alone, and what is still wrong

The pages of the theorems aren't browsers. Where a script asks for something that a browser may have and the page doesn't know, the run stops, and the script comes out as it is. The theorem says so, too: two scripts that fail in the same way for lack of a `document` don't count as the same. That is so for a global that isn't there (`document`, `window`, `console`), a list of the globals, the message and the stack of an error that the standard throws, the time zone, the visitor's language, the clock, random numbers. `tests/browser` has scripts for these.

Still taken from lean-web's model of an engine, so a script that shows one of them can come out wrong:

- how often, and in which order, `sort` calls its comparison;
- properties that engines give built-in objects beyond the standard, such as `Error.captureStackTrace`.

## What comes next

- **States with unknowns.** The click counter needs a state in which the count is some number, and a click proved for every number. Runs with unknowns in the place of what comes from outside need the same ([spec 020](specs/020-machine-relations/spec.md) FR8, FR9). That is proved for the machine's store and for 107 of its 200 primitives, and not yet for its conditions and steps.
- **The rest of the machine.** Up to addresses and garbage, the steps that the two scripts of `tests/click` take have their proof. A script that takes another step comes out as it is.
- **A real page**: more than one button, events, elements that a script makes, timers, the network.

The specs say how it is going to work: [architecture](specs/001-architecture/spec.md), [rules](specs/002-project-rules/spec.md), [equivalence](specs/010-observational-equivalence/spec.md), [relations between runs](specs/020-machine-relations/spec.md), [the abstract interpreter](specs/030-abstract-interpreter/spec.md), [transformations](specs/040-transformations/spec.md), [syntax and printing](specs/050-syntax-and-printing/spec.md), [benchmarks](specs/060-benchmarks-and-conformance/spec.md), [milestones](specs/070-milestones-and-lanes/spec.md). Most of what they ask for doesn't exist yet and is marked TODO there.

## Build it

You need [elan](https://github.com/leanprover/elan), which brings Lean.

```
git clone https://github.com/vjeux/lean-js-minifier && cd lean-js-minifier
lake build
lake exe lean-js-minifier tests/samples/shop.js --report
```

MIT licensed.
