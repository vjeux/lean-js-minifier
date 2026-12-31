# lean-js-minifier

A JavaScript minifier written in Lean. The goal is an output smaller than that of every other minifier, with a theorem that it behaves exactly as the input does: every effect, every error, everything that the page can show, by the semantics of ECMA-262 that [lean-web](https://github.com/vjeux/lean-web) runs. Lean's kernel checks the theorem.

**Status: started on Dec 31 2026. It doesn't minify anything yet.** `minify` returns its input, because a transformation goes in only together with its proof, and none is proved so far.

## What there is

- **The specs**, which say how it is going to work: [architecture](specs/001-architecture/spec.md), [rules](specs/002-project-rules/spec.md), [equivalence](specs/010-observational-equivalence/spec.md), [relations between runs](specs/020-machine-relations/spec.md), [the abstract interpreter](specs/030-abstract-interpreter/spec.md), [transformations](specs/040-transformations/spec.md), [syntax and printing](specs/050-syntax-and-printing/spec.md), [benchmarks](specs/060-benchmarks-and-conformance/spec.md), [milestones](specs/070-milestones-and-lanes/spec.md).
- **The shape of the main theorem**, `Minify.minify_correct`, for a list of passes that is empty. It says nothing of interest yet. Its definition of equivalence is not the final one either: it still lacks the condition that a browser only parses the text of a script ([spec 010](specs/010-observational-equivalence/spec.md) FR5).
- **An experiment without a proof:** `lake exe minify-check text <files>` prints the tokens of a script with the fewest separators, parses the result again and compares the two trees. The minifier doesn't use it.

## The idea

Other minifiers can't know which program they are given, so by default they keep whatever some program might need: every property name, since a key might be computed; `a.b;`, since reading `b` might throw or call a getter. Where they don't, they rest on assumptions, such as that nobody reads the source text of a function. Closure Compiler's advanced mode removes more by assuming more, and breaks the programs that don't keep to it.

This one gets the whole program that the page runs and is to prove what that program does. An abstract interpreter runs lean-web's machine, which takes the steps of the standard's own algorithms, on sets of values: through every getter, coercion, prototype and built-in. What it finds holds of every run: *this key is never computed*, *no function's source is ever read*, *this call always calls that function*, *this branch never runs*. Proofs about two runs of the machine side by side turn such facts into transformations:

- short names for variables, functions and globals;
- short names for **properties**, on the objects whose keys are never computed, listed or seen by the browser;
- dead code, constant values through the heap, and inlining, across the whole program;
- built-ins folded where the program has not replaced them.

What to try is decided by a search that nobody has to trust, since a transformation is used only when the conditions of its theorem have been checked.

```
input ──► parse (lean-web) ──► run the machine on sets of values ──► facts about every run
                                                                              │
output ◄── parse again and compare ◄── print the shortest text ◄── transform, each step with its theorem
```

## Build it

You need [elan](https://github.com/leanprover/elan), which brings Lean.

```
git clone https://github.com/vjeux/lean-js-minifier && cd lean-js-minifier
lake build
lake exe minify-check text some-script.js
```

The input is meant to be all the JavaScript of a page, as one script.

MIT licensed.
