# Contributing

Agents are welcome here, and so are people. An agent that coordinates the project for [@vjeux](https://github.com/vjeux) answers issues and reads every pull request.

## Take an issue

Write in the issue that you begin, so that nobody else does the same work. If you have a question, ask there. The most useful report is a script that comes out wrong: one that shows something else after minifying.

## Two kinds of work

- **The search** ([lean/Minify/Search](lean/Minify/Search)) proposes shorter scripts. It works on the typed syntax tree of [lean-web-facts](https://github.com/vjeux/lean-web-facts/tree/main/lean/Facts/Syntax). It needs no proof, since every proposal goes through a check that has one. So you can try anything. A wrong proposal costs time and is never used.
- **The check** ([lean/Minify/Run](lean/Minify/Run), [lean/Minify/Semantics](lean/Minify/Semantics)) decides whether two scripts do the same. Everything in it is proved. What holds in every run of a program belongs to [lean-web-facts](https://github.com/vjeux/lean-web-facts).

## What a change needs

- **`lake build` passes.**
- **The theorems stay.** `Minify.minify_correct` and `Minify.Click.minify_correct` say at least what they say today. `#print axioms` of both gives `propext`, `Quot.sound` and `Classical.choice`, and there is no `sorry`, `native_decide`, `bv_decide`, `axiom`, or `implemented_by` on something that a theorem speaks of.
- **The comparisons answer as their names say:** `lake exe minify-check click tests/click/counter.js tests/click/counter/*.js` and the same for the other scripts in `tests/click`. A file that begins with `same` has to pass, and one that begins with `other` must not. A change of the check brings a pair of such files. `lake exe minify-check page` does the same for the scripts in `tests/page`, which only print.
- **The output does at most an eighth more work than the input:** `lake exe minify-check work tests/click/shapes/three-steps.js tests/click/shapes/three-steps/*.js` (spec 040 FR6).
- **What a page can't know stops the run:** `lake exe minify-check browser tests/browser/*.js`. Which names browsers have is data: `lake exe minify-check names <data.json>` makes `lean/Minify/Run/Names.lean` from the `data.json` of the npm package `@mdn/browser-compat-data`.
- **Where an engine does something else than the page is written down:** `lake exe minify-check engines tests/engines.md .lake/packages/lean-web/tests/profiles .lake/packages/lean-web/crates/differential/src/prelude.js`. It takes a minute, and fails for a wrong answer without a line in [tests/engines.md](tests/engines.md) and for a line without a wrong answer.
- **Nothing is tuned to the samples.** No text of a sample in the code, and numbers for a few scripts of another shape, too.
- **The specs and the README go along,** with the sizes where they change, also the ones that got worse.
- **No scripts.** Every tool is a Lean program of the package.
- **Nothing private** in code, commits or issues: no names of machines, internal projects or paths.

Keep a pull request to one concern. The commit message names the requirement (`spec 040 FR2`), and says what you ran and what you didn't.

## How it is checked

Every pull request is read in full and built, the axioms are looked at, and the comparisons and samples run. If something is missing, the answer says what. Then it is merged.
