# lean-js-minifier

A JavaScript minifier written in Lean. The goal is an output smaller than that of every other minifier, with a theorem that it behaves exactly as the input does, by the semantics of ECMA-262 that [lean-web](https://github.com/vjeux/lean-web) runs. Lean's kernel checks the theorem.

**Status: an experiment, started on Dec 31 2026. It leaves scripts that use the browser as they are, so it does nothing for a web site yet.**

## What works

Scripts that run from start to end and take nothing from outside. `minify` runs the script in lean-web's machine, once with the answers of each of three engines (V8, SpiderMonkey, JavaScriptCore), tries shorter scripts, runs those too, and keeps the shortest one that shows the same. How a shorter script was found doesn't matter, so the search needs no proof.

`theorem Minify.minify_correct` says that the output prints the same and throws the same, in the same order, **on the page of `Minify.Page`**: ECMA-262 with Annex B and a function `print`, in lean-web's model of each engine. It rests on `propext`, `Quot.sound` and `Classical.choice`.

Sizes in bytes of the programs in `tests/samples`:

- `shop.js`, 1,309: here 53, Terser 723, esbuild 740, UglifyJS 745. Closure Compiler doesn't read its private field.
- `shop-without-private.js`, 1,284: here 53, Closure Compiler (advanced) 514, UglifyJS 691, Terser 696, esbuild 713.
- `list.js`, 1,409: **Closure Compiler (advanced) 485**, here 531, UglifyJS 595, Terser 644, esbuild 667.

The 53 bytes are what the program prints: it has no input, so its answers are known. That can't be done for a program that has one.

## What it leaves alone, and what is still wrong

The page of the theorem isn't a browser. Where a script asks for something that a browser may have and this page doesn't know, the run stops, and the script comes out as it is: a global that isn't there (`document`, `window`, `console`), a list of the globals, the message and the stack of an error that the standard throws, the time zone, the visitor's language, the clock, random numbers. `tests/browser` has scripts for these.

Still taken from lean-web's model of an engine, so a script that shows one of them can come out wrong:

- how often, and in which order, `sort` calls its comparison;
- properties that engines give built-in objects beyond the standard, such as `Error.captureStackTrace`.

## What comes next

Runs with **unknowns** in the place of what comes from outside, so that one run stands for all ([spec 020](specs/020-machine-relations/spec.md) FR8, FR9). It is proved for the machine's store and for 100 of its 200 primitives. The other primitives, the conditions, the actions, the step and the comparison are still to do. A page that never ends needs more than that: a proof that the two scripts stay in step. The first such page is `Minify.Click`, with a script, a button and a visitor who clicks it. The two scripts of `tests/click` run on it. Nothing is proved about it yet, and `minify` doesn't use it.

The specs say how it is going to work: [architecture](specs/001-architecture/spec.md), [rules](specs/002-project-rules/spec.md), [equivalence](specs/010-observational-equivalence/spec.md), [relations between runs](specs/020-machine-relations/spec.md), [the abstract interpreter](specs/030-abstract-interpreter/spec.md), [transformations](specs/040-transformations/spec.md), [syntax and printing](specs/050-syntax-and-printing/spec.md), [benchmarks](specs/060-benchmarks-and-conformance/spec.md), [milestones](specs/070-milestones-and-lanes/spec.md). Most of what they ask for doesn't exist yet and is marked TODO there.

## Build it

You need [elan](https://github.com/leanprover/elan), which brings Lean.

```
git clone https://github.com/vjeux/lean-js-minifier && cd lean-js-minifier
lake build
lake exe lean-js-minifier tests/samples/shop.js --report
```

MIT licensed.
