**ID**: `050-syntax-and-printing` · **Created**: 2026-12-31 · **Status**: Draft · **Decider**: vjeux · **Owner**: syntax · **Builds on**: spec 001; lean-web-facts spec 050

# What a transformation claims, and the command line

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

How sources become trees, and trees the shortest text, is in lean-web-facts (its spec 050, with FR1 to FR5 of what was here). This spec is about what the minifier does with that: the names that it gives, the check that a text means the tree that a transformation claimed, and how the minifier is called. The parser is lean-web's, with its theorems: a tree it gives is the parse of the text by the standard's grammar, and the only one (lean-web spec 015 FR2, FR3). So the check needs no theorem about the printer: it parses what was printed and compares.

## Terms

- **Tree**, **View**, **Token text**: as in lean-web-facts spec 050.
- **Shape**: a tree without its positions: the alternatives, the grammatical parameters, strictness, the children and the covered nodes.

## Requirements

- **FR6 — Names.** What is printed MUST have a binding's name as the renaming says, and never a name that is reserved where it stands (`await` and `yield` where they are keywords, `let` in strict code, `arguments` and `eval` where binding them is an error), or that is not an IdentifierName. A source that the parser refuses is the minifier's output as it is (spec 001 FR2).
- **FR7 — The check.** `def Minify.check : (src out : Source) → Claim → Bool` MUST parse `out` with the same parser and compare its tree with the input's under the claim: for the text claims (spec 040 T1, T2), the same shape and the same token texts or the same token values where the claim allows; for a renaming, the same shape with the names renamed; for a rewrite, the same tree outside of the hole and the claimed subtree in it. `theorem Minify.check_sound` MUST state that when the check says `true`, the tree that the machine will parse from `out` (lean-web's `Parse.sound`, the only one) stands in the claimed relation to the input's. The check MUST take time linear in the size of the two trees.
- **FR8 — The command line.** `lake exe lean-js-minifier <input.js> -o <output.js>` MUST minify a file, print what each pass removed and how long it took with `--report`, and accept `--passes` to name the passes to run (all of them by default), for measurements. `--page` names the page that the theorem is about (lean-web-facts spec 010 FR2). It MUST NOT have options that change what is assumed of the program: there are no assumptions to change.
- **FR9 — Fast enough.** Parsing, reading the view, printing and the check MUST together take less than the time of one pass of the analysis on every file of the corpus (spec 060), and their times are reported. lean-web's parser read 1,080,205 code units (React DOM 18's development build) in 9.5 seconds on one core, which is the order of magnitude to keep.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR6 | `def Minify.Search.variableNames`, which gives no reserved name; TODO `lake exe minify-check names` | conformance |
| FR7 | `lake exe minify-check text` for the claim of T1 (`def Facts.Syntax.checkText`); TODO `theorem Minify.check_sound` | proof |
| FR8 | TODO `lake exe lean-js-minifier --help` | integration |
| FR9 | TODO `lake exe minify-bench --syntax` | integration |

`lake exe minify-check view` and `minify-check trees` verify lean-web-facts spec 050 FR2 to FR5.

## Decision log

### DEC-2 — The tree, its reader and its printer are in the library

Other tools need them, too. The numbers of the requirements stay, so FR1 to FR5 and DEC-1 (the parser decides, so the printer needs no proof) are found there. Coordinator's decision, Dec 31 2026.
