**ID**: `001-architecture` · **Created**: 2026-12-31 · **Status**: Draft · **Decider**: vjeux · **Owner**: coordinator · **Builds on**: lean-web (github.com/vjeux/lean-web)

# Architecture

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

A JavaScript minifier, written in Lean, that makes the whole program of a web site as small as it can be, and whose output is **proved** to have the same observable behavior as its input, by Lean's kernel, against the semantics of ECMA-262 that lean-web runs: its machine, which executes the standard's own algorithms step by step (vjeux, Dec 31 2026: "it needs to have the same exact observable behavior as per the ecma spec", "use the lean-web ecma spec as base", "The minifier needs to be proven to be correct").

The input is **all the JavaScript that the page runs** (vjeux, Dec 31 2026: "The js is expected to be the entire js running on the website"). Nothing else calls into it or reads its names. What must stay the same is only what the browser can observe: what is handed to it, what it is asked to do, and the effects that follow.

The proofs are not a check on the side of a conventional minifier: they are how it **does better** than the conventional ones (vjeux, Dec 31 2026: "The whole point of this is to use whole machine proofs so we can achieve better results. If we don't then we're limited with what existing minifiers can do"). Terser, UglifyJS, esbuild and SWC can't know which program they are given, so by default they keep what some program might need: every property name, every method that might be called by a computed name, every read of a property that might throw or call a getter. Even so they rest on assumptions about programs, such as that nobody reads the source text of a function. Closure Compiler's advanced mode renames and removes more by assuming more, and breaks the programs that don't keep to it. Here, every such assumption is to be replaced by a **fact about this program, proved from the machine**: a whole-program abstract interpreter of lean-web's machine, proved sound once, says what each run of this program can do, through every getter, coercion, prototype lookup and built-in, because it executes the standard's own steps. Simulation proofs between two runs of the machine turn those facts into transformations. The search that decides what to try is untrusted; every step it takes comes with a theorem.

## Terms

- **The machine**: lean-web's `Ecma.Machine.step`, generic in a model `M` (with its laws) and a host `H` (`Ecma.HostOps`), running a lowered program `P` (the algorithms of ES2026 with Annex B, linked with the host's algorithms). It is the only definition of what a program does (lean-web spec 011).
- **Source**: the text of the input, in UTF-16 code units, as the machine gets it.
- **Observation**: what a run shows to the outside: lean-web's `Host.Observation` (effects log, uncaught errors, final environment, exit), without the step counts and the causes (lean-web-facts spec 010 FR3).
- **Equivalent**: two sources are equivalent when, for every host that keeps the host contract (lean-web-facts spec 010 FR5), every model that satisfies the laws, and every stream of choices, their runs have the same observation, or both run for ever with the same effects (lean-web-facts spec 010 FR6).
- **Fact**: a statement about every run of a source (a property name is never read, a function's source text is never observed, a call always calls this function, a value is constant, this code never runs), proved by the abstract interpreter's soundness theorem (spec 030).
- **Transformation**: a function from sources to sources with a theorem: when its facts hold of the input, the output is equivalent to it (spec 040).
- **Pass**: one transformation in the pipeline, with the analysis run on its input.
- **Search**: the untrusted part, which proposes what to transform where (names to give, functions to inline, rewrites to try). It is never part of a proof.
- **Trusted base**: what the theorem's meaning rests on: Lean's kernel, lean-web's machine and transcription of ECMA-262 (the semantics itself), lean-web's parser and its theorems, and the statement of the main theorem (FR2). Nothing of this project's code is in it.

## The pipeline

```
source ──► parse (lean-web's EcmaParse, Annex B grammar) ──► Parse Nodes
              │
              ▼
        analyze (spec 030: abstract interpreter of the machine) ──► facts, proved
              │
              ▼
        transform (spec 040: passes, each with its theorem; the search picks)
              │
              ▼
        print (lean-web-facts spec 050: shortest text) ──► re-parse ──► the tree each pass claimed (spec 050)
              │
              ▼
        repeat while it gets smaller ──► output
```

Each pass analyzes its own input: a fact is about the source it was proved of. A pass whose facts do not hold, or whose printed text does not parse back to the tree it claimed, leaves its input as it was.

## Requirements

- **FR1 — Lean, on lean-web.** The minifier MUST be written in Lean 4, as a Lake package that requires lean-web-facts at a pinned commit, which brings lean-web, and nothing else (no Mathlib, no other package), with the same `lean-toolchain` as lean-web. It MUST parse with lean-web's parser and state its theorems against lean-web's machine. It MUST NOT define a semantics of JavaScript of its own: where a proof needs a simpler view of the machine, the view is defined in terms of the machine and proved to agree with it (lean-web-facts spec 020).
- **FR2 — The main theorem.** `theorem Minify.minify_correct` MUST state, for every source `src` that the parser accepts as a Script, `Equivalent src (minify src)` (lean-web-facts spec 010 FR6), with no hypotheses other than the host contract of lean-web-facts spec 010 FR5, for lean-web's exact model (and every lawful model where lean-web-facts spec 010 FR1 allows). It MUST be checked by stock Lean's kernel and rest on no axioms other than `propext`, `Quot.sound` and `Classical.choice` (spec 002 FR1). A source the parser refuses is returned as it is. For a page that knows less than a browser (lean-web-facts spec 010 FR9), the theorem says that the script comes out as it is, or as one that can stand for it on that page.
- **FR3 — Closed world.** The input is the whole program of the page. Names that only the program itself uses (its globals, its properties, its functions) MAY be renamed or removed, as far as the facts allow. What the host can reach stays: the host contract (lean-web-facts spec 010 FR5) says what that is, and the analysis treats the host as code it cannot see, which may do anything the contract allows with what it is given (spec 030 FR9).
- **FR4 — Facts from the whole machine.** Every fact a transformation uses MUST come from the abstract interpreter of the machine (spec 030), or from a theorem about the machine (lean-web-facts spec 020). No transformation MAY rest on an assumption about programs or environments that is not such a fact: not "getters have no side effects", not "built-ins are not changed", not "nobody calls `toString` on a function", not "property names are not computed".
- **FR5 — Untrusted search, proved steps.** What to try is the search's choice, which MAY use any heuristic, cost model or search procedure (spec 040 FR4). Whether the result is used is decided by proved code only: the pass's preconditions, checked on the facts, and the check that the printed text parses to the claimed tree (spec 050 FR7), or a comparison of the two scripts that has a theorem of its own (spec 030 FR12, FR13).
- **FR6 — As small as possible.** The output MUST be measured against Terser, UglifyJS, esbuild, SWC and Closure Compiler (simple and advanced) on the corpus of spec 060, in bytes, gzip and brotli, at every release. The goal is to be smaller than every one of them on every file of the corpus. Where it is not, the report says by how much and why.
- **FR7 — Every file runs.** The minifier MUST give an output for every input it parses, in time and memory that the spec 060 benchmarks report. A pass that cannot finish within its budget leaves its input as it was; the theorem holds either way.
- **FR8 — Exact, also where others are not.** The minifier MUST keep what ECMA-262 makes observable even where other minifiers drop it: the source text of functions (`Function.prototype.toString`), their `name` and `length`, the order of properties, the `arguments` object, `new.target`, the identity of functions and objects, exceptions and the order of side effects. It changes them only where a fact says that no run observes them.

## How the proofs make it smaller

What other minifiers leave in the output, and what replaces their assumptions here (spec 040 has each transformation; spec 030 the facts):

1. **Property names.** On large applications the longest remaining words are property names (`memoizedState`, `pendingProps`, `updateQueue`). Terser, UglifyJS, esbuild and SWC never rename them by default; Closure's advanced mode does, and breaks programs that compute names, enumerate keys, or hand objects to the browser. Here a property is renamed on exactly the objects that the analysis proves never reach the host or an operation that lists keys, and whose keys are never computed from data.
2. **Global names.** With the whole program, every global binding can get a short name once the analysis proves that the host never reads it by its name (as `window.onload`, a named property, or a string).
3. **Code that never runs.** Methods and functions that no run calls, branches that no run takes, from the facts of the whole program rather than from syntax.
4. **Values through the heap.** A property of a configuration object, a field set once in a constructor, a value that is the same in every run: folded, and the code that tested it removed.
5. **Built-ins.** `"abc".length`, `[a, b].join("")`, `Math.max(1, 2)` are folded where the analysis proves that the built-in is still the original one at that point, since it tracks the whole store from the realm's creation.
6. **No assumption is needed.** Where Terser keeps `a.b;` because a getter might be there, or removes it with `pure_getters` and is wrong when one is, the analysis knows which.
7. **The best of what is equivalent.** Names chosen for the smallest compressed output, the shortest forms of literals and expressions: proved rewrites, and a search that may try anything, since nothing it does can be wrong.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `lakefile.toml` has one `require`, lean-web-facts at a commit; `lean-toolchain` is lean-web's | review |
| FR2 | `theorem Minify.minify_correct`, for the page of `Minify.Page`, which only prints; `theorem Minify.Click.minify_correct`, for the page with a button; TODO for every host that keeps the contract; TODO `lake exe minify-check axioms` | proof |
| FR3 | TODO lean-web-facts spec 010 FR5, spec 030 FR9 | proof |
| FR4 | TODO every transformation theorem of spec 040 takes the facts of spec 030 and no other hypothesis | proof |
| FR5 | TODO `theorem Minify.pass_correct` for the generic guarded pass; spec 050 FR7 | proof |
| FR6 | TODO `lake exe minify-bench` (spec 060 FR4) | integration |
| FR7 | TODO spec 060 FR5: every file of the corpus gives an output within its budget | integration |
| FR8 | TODO spec 060 FR7: the exactness tests | conformance |

## Decision log

### DEC-1 — The machine is the semantics, and the proofs are about it

The theorem is about lean-web's machine, which runs the standard's algorithms, and not about a semantics of JavaScript written for this project: a second semantics would be one more text to hold against the standard, and every proof would be as good as its agreement with it. vjeux, Dec 31 2026: "use the lean-web ecma spec as base".

### DEC-2 — Facts about the whole program, from the whole machine

The transformations that make other minifiers' outputs larger than they need to be are exactly the ones that are only right for some programs. So the minifier proves, for the program it is given, that it is one of them. The facts come from an abstract interpreter of the machine itself, not of a model of JavaScript: its soundness is proved once, by the machine's instructions and primitives, and then holds for every construct of the language, every built-in and every algorithm of the host that is linked into the program, without a proof for each. vjeux, Dec 31 2026: "The whole point of this is to use whole machine proofs so we can achieve better results. If we don't then we're limited with what existing minifiers can do".

A checker of the output that only accepts what can be seen from the syntax (same tree, consistent renaming) was rejected as the foundation: it can prove nothing that a syntactic minifier could not do, and even the removal of white space is not right in general by syntax alone, since `Function.prototype.toString` gives a function's source text (§20.2.3.5).

### DEC-3 — The search is untrusted

Which names to give, what to inline and in what order are questions of cost, and the best answers come from heuristics and search that would be very hard to prove. They need no proof: a transformation is used only when its proved preconditions hold, and its output is checked to be the tree it claims. So the search can be as aggressive as it likes. Coordinator's decision, Dec 31 2026.

### DEC-5 — What is proved of every run is a library

What holds in every run of a program is no matter of minifying, and other tools need it, too. It is in [lean-web-facts](https://github.com/vjeux/lean-web-facts), with the specs 020 (relations between runs) and 025 (the library). vjeux, Dec 31 2026: "Can you split the repo into two, lean-web-facts and lean-js-minifier".

### DEC-4 — The whole program, and a host that may do what its contract allows

The input is everything that runs on the page (vjeux, Dec 31 2026). The browser is not part of the input: until lean-web's web platform runs pages, the analysis treats the host as code it cannot see, which may do whatever the host contract allows with what it is handed (lean-web-facts spec 010 FR5). That is sound for every browser that keeps the contract, and the precision that is lost is only about values that reach the host. When lean-web's host runs, its algorithms are part of the program the machine runs, and the analysis sees them like any other. Coordinator's decision, Dec 31 2026.
