**ID**: `070-milestones-and-lanes` · **Created**: 2026-12-31 · **Status**: Draft · **Decider**: vjeux · **Owner**: coordinator · **Builds on**: every other spec

# Milestones and lanes

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

The order in which the project is built, what counts as done at each step, and who builds what.

## Milestones

Each milestone holds on `main` only when everything it lists is proved, built from a clean clone, and measured.

- **M0 — Foundations.** This repository; the specs; the package requiring lean-web at a pinned commit; `Minify.minify` and `Minify.minify_correct` for scripts that run to their end and take nothing from outside, on a page that only prints (lean-web-facts spec 030 FR12); any other script comes out as it is; parsing, the view and the printer of lean-web-facts spec 050 with the check of spec 050; the competitors' numbers on the corpus (spec 060 FR4).
- **M1 — Equivalence.** All of lean-web-facts spec 010: script runs, the test host and its contract, behaviors, equivalence, and the simulation theorems; and the first page that never ends, the one with a button, for scripts whose states come back or are the same but for some Numbers and Strings (spec 030 FR13).
- **M2 — Text.** T1 with its theorem: the text renaming (lean-web-facts spec 020 FR4.1), the abstract interpreter with `sourceTextUnread` and the marks of the text renaming (spec 030), the printer's separators (lean-web-facts spec 050 FR3), the check (spec 050 FR7). The first minified files with a proof.
- **M3 — Names.** T2 and T3: literals and the names of bindings, globals included.
- **M4 — Keys.** T4: property keys.
- **M5 — Rewrites.** lean-web-facts spec 020 FR2, FR5, FR6, and T5 to T8.
- **M6 — The rest.** T9 and T10; the search: names chosen for the compressed size, rewrites by equality saturation; modules.

## Lanes

A lane is an agent with one part of the project, which it finishes before it takes another (vjeux, on lean-web: "I want completion over a bunch of half done"). Lanes hand off commits on branches of the shared repository; the coordinator reads them, runs the checks, lands them on `main` and pushes to GitHub.

| Lane | Specs | First work |
|---|---|---|
| relate | 010, lean-web-facts spec 020 | M1, then the text renaming of M2, then the name and key renamings, then FR2 and FR5 of lean-web-facts spec 020 |
| absint | 030 | the domains, the abstract step and its soundness for every instruction and primitive, the checker, then the facts in the order M2, M3, M4 need them |
| syntax | 050 | the view, the printer and the check for M0 and M2, the literals and names of M3 |
| bench | 060 | the corpus, the competitors and the report for M0, then the behavior, exactness and test262 checks |
| coordinator | 001, 002, 040, 070 | the guarded passes and their theorems from the lanes' parts, landings, releases |

## Requirements

- **FR1 — One lane, one part, finished.** A lane MUST finish its part (written, proved, tested, measured) before it takes another, and MUST NOT change another lane's part without that lane's word.
- **FR2 — Hand-offs.** A hand-off is a branch with commits that build from a clean clone, pass `lake exe minify-check axioms`, and name in each message the requirements they serve and what was run (spec 002 FR7).
- **FR3 — Status from the repository.** What is done is what is on `main`; `lake exe minify-check specs` says for each requirement whether its verification exists.
