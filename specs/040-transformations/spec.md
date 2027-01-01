**ID**: `040-transformations` · **Created**: 2026-12-31 · **Status**: Draft · **Decider**: vjeux · **Owner**: passes · **Builds on**: lean-web-facts spec 010, lean-web-facts spec 020, spec 030, spec 050

# Transformations

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Every way the minifier changes a program, with the facts it needs, the relation that proves it, and the theorem. A transformation is in the pipeline only with its theorem (spec 002 FR3). The list is in the order in which they come: what removes the most first, renamings before rewrites, since renamings need only the theorems of lean-web-facts spec 020 FR4 and rewrites the theorems of FR5 and FR6 as well.

## Terms

- **Claim**: what a transformation says the output's tree is, in terms of the input's: the same tree with other text (T1, T2), the same tree with names renamed by `π` (T3, T4), the input's tree with a subtree replaced (T5 to T10). The check of spec 050 FR7 verifies the claim on the printed text.
- **Guarded pass** (`Minify.Pass`): a transformation with a check of its facts on the invariant of its input; when the check or the claim fails, its output is its input.

## Requirements

- **FR1 — One theorem per transformation.** Each transformation `T` MUST have `theorem Minify.T.correct : facts T src inv → check inv src → claim T src out → Equivalent src out`, whose only hypotheses are its facts (spec 030 FR7), the checked invariant (spec 030 FR5) and its claim, which the printed text has been checked to fulfil (spec 050 FR7). `theorem Minify.pass_correct` lifts each to its guarded pass, and `Minify.minify_correct` (spec 001 FR2) follows from the passes by `Equivalent.trans`.
- **FR2 — The catalogue.** These transformations MUST be built, in this order of milestones (spec 070):
  - **T1 — Text.** White space, comments, line breaks and the choice between `;` and a line break where §12.10 inserts one, with the tree the same. Facts: `sourceTextUnread` for every function whose text changes (spec 030 FR7.1), or those functions are printed as they were. Relation: the text renaming (lean-web-facts spec 020 FR4.1). This is all that a minifier of white space does, and even it needs the analysis: a program can read the text of its functions.
  - **T2 — Literals.** A string literal with other quotes or escapes, a numeric literal in its shortest form (`1e3`, `.5`, `0xff` or `255`), with the same value (SV, MV) and a tree of the same shape. Facts: those of T1, and that the literal is not a directive (§11.2.1 reads its exact text), and for a template, that its raw strings are not read (TRV is observable through a tag). Relation: as T1, with the tokens' values equal.
  - **T3 — Names of bindings.** Every binding of the program, global ones included (spec 001 FR3), gets a short name, the more frequent ones the shorter, with names reused where scopes allow. Facts: `marks` for the renaming of these Strings (spec 030 FR7.4): the names reach only the operations of Environment Records and comparisons with names that `π` keeps; a global's name reaches the host only as a key of the global object that the host never reads (`keysRead`, `reachesHost`); the `name` of a function whose binding is renamed (SetFunctionName) is not read (`keysRead` on its object); `eval`, `with` and `Function` see no renamed binding. Relation: the name renaming (lean-web-facts spec 020 FR4.2). Where a fact does not hold, the binding keeps its name, and the others still get theirs.
  - **T4 — Property keys.** The keys of properties of objects from a set of allocation sites get short names. Facts: no step uses a key on these objects that is not known (`keysRead`), they do not reach the host (`reachesHost`), and keys that are listed (`Object.keys`, `for`-`in`, JSON, spread) flow only to operations that are equivariant for the renaming (`marks`). Relation: the key renaming (lean-web-facts spec 020 FR4.3). This is the transformation that other minifiers only do by assumption (spec 001, "How the proofs make it smaller").
  - **T5 — Values.** An expression whose Evaluation always returns the same primitive value without an effect is replaced by the shortest literal of it (`values`, `effects`), and so is a read of a binding or a property that is constant in every run. Relation: FR5 of lean-web-facts spec 020, with the rules (lean-web-facts spec 020 FR6) of the two subtrees.
  - **T6 — Code that never runs.** Statements and functions that no run evaluates (`neverRuns`) are removed, and branches of `if` and `?:` whose test is known (`values`).
  - **T7 — Unused results.** An expression whose value is not used and whose Evaluation has no effect, and returns, is removed; a binding nobody reads is removed with its initializer when that has none. Whether it returns MUST be proved, not assumed: the transformation removes only code that the rules of lean-web-facts spec 020 FR6 show to return (no loop, no call, or a call to a function whose body does), since removing a loop that never ends changes the behavior.
  - **T8 — Equivalent forms.** Rewrites from a list of proved equalities between the Evaluations of two forms, under side conditions that are facts: `undefined` and `void 0`, `true` and `!0`, `if (a) b;` and `a && b;` where the completion value is not observed, `a === b` and `a == b` when both have one type, merged declarations, removed braces and parentheses. Each pair is a theorem about the machine (lean-web-facts spec 020 FR6).
  - **T9 — Inlining.** A function called at one place, or small enough, is put in the place of its calls. Facts: `callees` has one function at those calls, the function object is otherwise not observed (its identity, `name`, `length`, `prototype`, source text), and what the body does with `this`, `arguments` and `new.target` is the same at the place of the call.
  - **T10 — Objects that never leave.** An object that never reaches the host or an operation that lists its keys, and whose properties are known, is replaced by variables, one per property.
- **FR3 — Exactness is never traded.** A transformation MUST NOT change anything of spec 001 FR8 that a fact does not say is unobserved. When a fact is missing, the transformation leaves that part, and only that part, as it was.
- **FR4 — The search.** For each transformation the search (spec 001 DEC-3) MAY decide anything: which names go to which bindings (by frequency, by the size of the compressed output, by an optimal assignment), the order of the passes, which rewrites to try, how many rounds. Its decisions MUST be data that the guarded pass checks, never a part of a proof.
  - It MAY propose changes that are mostly wrong, and throw those out with an evaluator that nobody trusts, as long as the check decides about what comes out (DEC-2).
  - It MUST ask the check a limited number of times, and what it finds MUST depend on the script alone: not on the time, and not on the number of cores.
  - It SHOULD go down many ways and not one (DEC-4), and say no to a proposal where the evaluator doesn't know an answer.
  - It SHOULD propose no script that does more than twice what the given one does (DEC-3), and none that the model takes for the same though real engines differ there: a comparison for `sort` that gives no order, or `print` with several arguments.
- **FR6 — At most an eighth more work.** The output MUST take at most an eighth more steps of the machine than the input: until the page ends or waits for the first time, and after each event, for as many events as the quick evaluator looks at (`visitFor`). The machine counts, in the engine of the first browser (`Search.stepsOf`). A script that takes more is refused like one that shows something else. The option `--any-work` lifts the limit (DEC-6).
- **FR5 — Each pass is measured.** `lake exe minify-bench --passes` MUST report, for each file of the corpus, how many bytes, gzipped bytes and brotli bytes each pass removes, and how many of its candidates it left for lack of a fact, by the fact that was missing.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | TODO `theorem Minify.T1.correct` … `theorem Minify.T10.correct`; `theorem Minify.pass_correct`; `theorem Minify.minify_correct` | proof |
| FR2 | TODO each transformation's theorem, and its row in `minify-bench --passes` | proof, integration |
| FR3 | TODO spec 060 FR7 | conformance |
| FR4 | `def Minify.Search.best`, which starts from the simple form of a script (`def Minify.Search.simplify`, with names from `def Minify.Search.named`) and goes through its variants (`def Minify.Search.explore`); `lake exe minify-check quick` (the quick evaluator shows what the machine shows, or says that it doesn't know); TODO the search's output is a value of `Minify.Plan`, read by the guarded passes | unit, conformance |
| FR5 | TODO `lake exe minify-bench --passes` | integration |
| FR6 | `lake exe minify-check work tests/click/shapes/three-steps.js tests/click/shapes/three-steps/*.js`: with `let` the short script does less than the input, and with `var` 59% more | conformance |

## Decision log

### DEC-2 — A quick evaluator before the check

One check takes from a tenth of a second to minutes, and the best scripts are found by changes of which nine out of ten are wrong: a part left out, a constant in the place of a part, two variables as one. `Minify.Search.Quick` runs a script of this size in less than a millisecond. It is no proof and no second semantics: it knows a part of ECMA-262, stops where it doesn't know an answer, and a mistake in it costs a proposal and is never a wrong output. Where it stops for the given script, the search tries only the simple forms, with the check alone. Written by helper 2, Dec 31 2026.

### DEC-3 — Short, and not slow

Shorter scripts can be much slower: a sort can become an insertion into a list, and a loop can go through everything again in each round. The search gives a proposal twice what the given script needs, measured in calls and rounds of loops, and some more for short scripts. Recommended by helper 2, Dec 31 2026; the coordinator can change the number (`Goal.fuel`).

### DEC-4 — Many ways down

The search changes one thing after the other, and where it ends depends on what it changed first: of 256 random ways, five made 128 bytes of `tests/click/shapes/lamp.js`, and the usual one 217. So it takes up to 128 ways, until the best end was found eight times, and goes on from the best three, from scripts nearby that are a bit longer. A rule that does several steps at once helps more than more ways do: since a class can become functions in one step, 58 of the 256 ways come to 128 bytes. All of that is counted in variants (`Goal.limit`, `Effort`). Written by helper 2, Dec 31 2026.

### DEC-5 — Large files by their parts

A file is often made of several programs. The search cuts it where no variable is on both sides, and runs each part alone: when the parts show together what the whole shows, each of them is a search of its own (`Minify.Search.separate`, `pieces`, `byParts`), which asks the check about its part alone (`solvePart`). So what the check refuses is found in the part where it is. Then the search goes on from all of them together, and the check looks at the whole once. Where a part is shorter as its answers, it only prints these. With the program of Dec 31 a file of 13 test programs, 21.7 KB, came to 3,361 bytes in 44 s that way, and without it to 5,380 in 93 s. The largest file of tests/large, 158 KB, takes three minutes, of which the machine needs more than one for the script itself.

A large part begins with a larger step, too: what never runs goes at once, and what always has the same value becomes that value (`Minify.Search.swept`). A library of 25 KB of which three functions are used comes to 1,120 bytes in 16 s. Written by helper 2, Dec 31 2026.

### DEC-6 — A limit for the work

Shorter scripts can do more at each event: a function in the place of three assignments, a list that is made anew at every click. Of the 16 pages of tests/click that had been minified, three took 18% to 59% more steps per click than the input. An eighth more is the limit now, for loading and for each event, and the coordinator can change the number (`Search.Work`). So a cache that saves work stays, such as the one that React Compiler puts into an app, since the page does more without it.

The limit costs nothing on these pages. Most of the work was for the variables of the script: one that is declared with `var` is a property of the global object and takes some 300 steps to read, and one with `let` a third of that, with the same number of letters. The output has `let` now wherever the page shows the same with it. So 14 of the 16 pages take 22% to 83% fewer steps per click than the input, `three-steps.js` between 18% fewer and 4% more, and `words.js` 7% more. Loading takes 27% to 75% fewer on all of them. Two scripts that end got longer: `primes.js` has 218 bytes and would have 192, `matrix.js` 330 and 319.

The search has to know the work of a script before the machine counts it. So the evaluator has a price for each thing that a script does (`Quick/Costs.lean`), measured with the machine. The sum is within a tenth of the machine's count for a click, and mostly within 15% for a script that ends. What is too much counts as length, so that the search finds its way back (`Goal.sizeWith`). Written by helper 2, Jan 1 2027; the limit is the coordinator's decision.

### DEC-1 — Renamings first

T1 to T4 need only that the machine is equivariant (lean-web-facts spec 020 FR4), with the facts; they keep the tree's shape, so both runs take the same steps. They are also what removes the most from real programs: white space, comments and long names. Rewrites need runs in pieces and rules per construct, and come after. Coordinator's decision, Dec 31 2026.
