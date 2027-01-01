**ID**: `002-project-rules` · **Created**: 2026-12-31 · **Status**: Draft · **Decider**: vjeux · **Owner**: coordinator · **Builds on**: spec 001

# Project rules

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

The rules that every change follows, so that the main theorem means what it says, the repository stays public and readable, and nobody has to trust anybody's word.

## Requirements

- **FR1 — No axioms, no `sorry`.** No module MAY contain `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by` on anything a theorem mentions, `unsafe` definitions that a theorem mentions, or `bv_decide` (lean-web spec 051 DEC-3). `lake exe minify-check axioms` MUST list what every theorem rests on and fail unless it is `propext`, `Quot.sound` and `Classical.choice` at most. Stock Lean's kernel MUST check every module again (`lake exe minify-check replay`), since the build uses slean as lean-web does.
- **FR2 — The specs are the source of truth.** What the project is and does is in `specs/`. A change that changes what a spec says changes the spec in the same commit. A spec says what is, not what was.
- **FR3 — A transformation lands with its theorem.** No pass MAY be in the pipeline before its theorem of spec 040 FR1 is proved, unless its result is used only when a comparison of lean-web-facts spec 030 FR12 or FR13 says yes, which have theorems of their own. Work on a pass without its proof stays on a branch.
- **FR4 — Every theorem is strong enough.** For every theorem that a pass rests on, a test MUST show a wrong implementation that it refuses (lean-web spec 005 FR13): the statement could not be proved of it.
- **FR5 — Public.** The repository is public, under the MIT license. Nothing in it, in its history, its issues or its releases names anything that is not public: no private paths, machines, people or projects. Every fact in it is justified by public inputs.
- **FR6 — No scripts.** Every tool is a Lean program of the package (`lake exe …`); no shell script, no Python. A command line is one command.
- **FR7 — Each commit says why.** A commit message names the requirements it serves (`spec 040 FR2 T1`), says what changed, what was run, and what was not run.
- **FR8 — Reproducible.** A fresh clone with elan builds everything with `lake build`, and the tools fetch the inputs they need by pinned URLs and hashes.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | TODO `lake exe minify-check axioms`, `lake exe minify-check replay` | proof |
| FR2 | TODO `lake exe minify-check specs` (every theorem a verification plan names exists) | integration |
| FR3 | TODO `theorem Minify.minify_correct` covers every pass of the pipeline | proof |
| FR4 | TODO `Minify.Test.*_refuses` | unit |
| FR5, FR6, FR7, FR8 | TODO review | review |
