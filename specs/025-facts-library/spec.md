**ID**: `025-facts-library` · **Created**: 2026-12-31 · **Status**: Draft · **Decider**: vjeux · **Owner**: facts · **Builds on**: spec 020; lean-web spec 011

# Facts: what is proved of every run of a program

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

vjeux, Dec 31 2026: "Please write it in a way that we can build a really good library for a lot of use cases down the line." The minifier is the first user of `Facts`. Others could be a compiler that chooses data structures by what is known of the values, or a tool that finds code that never runs. So `Facts` says what holds of runs, and nothing of what somebody does with it.

## Requirements

- **FR1 — Apart.** No module of `lean/Facts` MAY import one of `lean/Minify`.
- **FR2 — A run with unknowns may refuse.** A function that runs with unknowns MUST be allowed to refuse any step, and then nothing is said. What it does give MUST hold for every value that the unknowns can have.
- **FR3 — Kinds of facts.** What is known of an unknown is a `Facts.Shape`. A new shape MUST need only its answers to a fixed list of questions, each with a proof.
- **FR4 — Terms.** What is computed of unknowns SHOULD be an entry in a table of terms (the count, the count plus 1, the text of that), so that two runs that compute the same term show the same for every value. Whoever makes the table is not trusted. Strings that are put together in another order of steps are the same String, so a concatenation MUST be looked up in a normal form: the parts of its parts, known Strings side by side as one, and no empty String. So are the two Numbers of a sum, a product, and of `&`, `^` and `|`: always in the same order.
- **FR5 — Summaries.** What an algorithm of the standard returns for unknown arguments MUST be a theorem about its steps, stated once for each algorithm, for any program that has these steps. What it leaves behind in the store is garbage.
- **FR6 — Cases.** Where the next step depends on an unknown, such as whether the count is more than 10, a run MUST be done once for each answer, and the answer is one thing more that is known there. A tree of `Facts.Cases` says which questions are asked and which terms are computed on the way to each leaf. What a check finds right at every leaf MUST be a theorem for every value of the unknowns. Whoever makes the tree is not trusted. Two programs that want to know the same SHOULD ask the same: whether two values are the same is one question for all comparisons that say the same of them, in whichever order the values come. Where a run stops, `Facts.Lacking` says what it would have to know.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | TODO a check of the imports | integration |
| FR2 | `inductive Facts.Alike`, `theorem Facts.eval_alike`, `theorem Facts.test_alike`, `theorem Facts.act_alike`, `theorem Facts.step_goes`; `lake exe minify-check click tests/click/list.js tests/click/list/*.js` (yes to a page that counts in a list, whose keys are parsed as numbers on the way, written shorter and with a loop; no to one that adds before it counts, and one with a longer list) | proof, conformance |
| FR3 | `theorem Facts.Shape.isA_sound` | proof |
| FR4 | `theorem Facts.Op.shape_sound`, `theorem Facts.Filling.Knows.withTerms`, `theorem Facts.join_sound`; `tests/click/counter/same-template.js`, `same-pieces.js` and `other-space.js` | proof, conformance |
| FR5 | `theorem Facts.Summary.all_right` (the text of a Number from `theorem Facts.string_of_number`, the operations on Numbers from `Facts.Calculating`, the comparisons from `Facts.Comparing`), `theorem Facts.Exact.follow_sound`; that the page has these steps: `theorem Minify.Click.has_steps`; `lake exe minify-check click tests/click/operators.js tests/click/operators/*.js` (yes to a page that calculates with a Number of the last click, written shorter, and with the Numbers in another order; no to one that shifts with `>>` in place of `>>>`, one that divides the other way round, and one that leaves out a sign) | proof, conformance |
| FR6 | `theorem Facts.Filling.Knows.assume`, `theorem Facts.Cases.goTo_sound`, `theorem Facts.Cases.goTo_same`; of the questions `theorem Facts.comparedUnknown_sound`, `theorem Facts.isOrdered_sound`, `theorem Facts.Summary.less_right` and `theorem Facts.Summary.truth_right`. TODO a script with a condition in `tests/click` | proof |

## Decision log

### DEC-1 — A library of its own

vjeux, Dec 31 2026, on helpers for the proofs: "No, keep it going. Please write it in a way that we can build a really good library for a lot of use cases down the line."
