**ID**: `050-syntax-and-printing` · **Created**: 2026-12-31 · **Status**: Draft · **Decider**: vjeux · **Owner**: syntax · **Builds on**: spec 001; lean-web spec 015

# Syntax and printing

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

How a source becomes trees and trees become the shortest text, and the check that the text means the tree that a transformation claimed. The parser is lean-web's, with its theorems: a tree it gives is the parse of the text by the standard's grammar, and the only one (lean-web spec 015 FR2, FR3). So the check needs no theorem about the printer: it parses what was printed and compares.

## Terms

- **Tree**: lean-web's `Ecma.ParseNode`: alternatives of the grammar, positions in UTF-16 code units, strictness, children and covered nodes.
- **Shape**: a tree without its positions: the alternatives, the grammatical parameters, strictness, the children and the covered nodes.
- **Token text**: the code units of a terminal's range.
- **View**: a typed syntax tree for the search (statements, expressions, patterns, with their nodes), read from a tree; it is untrusted, and never part of a claim.
- **Printer**: from a view, or from a tree with a renaming, to text.

## Requirements

- **FR1 — Parsed by lean-web.** A source MUST be parsed as a `Script` with lean-web's Annex B parser (`EcmaParse.Es2026.AnnexB.edition`), the grammar of browsers; a source that it refuses is the minifier's output as it is (spec 001 FR2). Modules SHOULD follow, with the parser of the main grammar and a script run for modules (spec 010 FR2).
- **FR2 — The view.** `Minify.Syntax.View` MUST read every construct of ES2026 from a tree into a typed tree with a link to its node, so that the search and the printer work on statements and expressions rather than on chains of productions. Reading MUST be total on trees that the parser gives; a construct the view does not have yet is kept as its node and printed from its tokens.
- **FR3 — The shortest separators.** Between two tokens the printer MUST put nothing when the lexer reads them back as the same two tokens, a space when it needs one, and a line break only where the tree has a semicolon that §12.10 inserted and keeping the line break is no longer (it is the same length as `;`). It MUST know the cases where two tokens run together (`a+ +b`, `a- -b`, `a+ ++b`, `1 .x` against `1.x`, a name and a keyword, `/` and a regular expression, `<!--` and `-->` of §B.1.1, `</script`), and the check (FR7) is what keeps it right.
- **FR4 — No more parentheses than the tree needs.** Printed from a view, an expression MUST have only the parentheses that its precedence and associativity need, and those that the grammar asks for (an object literal or `function` at the start of a statement, `let [` there, an arrow function's body that is an object literal, `in` inside the head of `for`, optional chains with `new`, `async` arrow heads, `yield` and `await` as names).
- **FR5 — Literals in their shortest forms.** For a String, the printer MUST choose the quote that needs the fewest escapes and the shortest escape of each code unit; for a Number, the shortest of its decimal, exponent and hexadecimal forms that has the same value. Which of these a transformation may use is spec 040 T2.
- **FR6 — Names.** The printer MUST print a binding's name as the renaming says, and never a name that is reserved where it stands (`await` and `yield` where they are keywords, `let` in strict code, `arguments` and `eval` where binding them is an error), or that is not an IdentifierName.
- **FR7 — The check.** `def Minify.Syntax.check : (src out : Source) → Claim → Bool` MUST parse `out` with the same parser and compare its tree with the input's under the claim: for the text claims (spec 040 T1, T2), the same shape and the same token texts or the same token values where the claim allows; for a renaming, the same shape with the names renamed; for a rewrite, the same tree outside of the hole and the claimed subtree in it. `theorem Minify.Syntax.check_sound` MUST state that when the check says `true`, the tree that the machine will parse from `out` (lean-web's `Parse.sound`, the only one) stands in the claimed relation to the input's. The check MUST take time linear in the size of the two trees.
- **FR8 — The command line.** `lake exe lean-js-minifier <input.js> -o <output.js>` MUST minify a file, print what each pass removed and how long it took with `--report`, and accept `--passes` to name the passes to run (all of them by default), for measurements. `--page` names the page that the theorem is about (spec 010 FR2). It MUST NOT have options that change what is assumed of the program: there are no assumptions to change.
- **FR9 — Fast enough.** Parsing, reading the view, printing and the check MUST together take less than the time of one pass of the analysis on every file of the corpus (spec 060), and their times are reported. lean-web's parser read 1,080,205 code units (React DOM 18's development build) in 9.5 seconds on one core, which is the order of magnitude to keep.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | TODO modules; scripts: `Minify.Syntax.parseScript` | unit |
| FR2 | `def Minify.Syntax.viewOf`; `lake exe minify-check view` (each file reads into a view, what is printed from it has the same tree but for what says nothing, and the same view): `tests/`, the JavaScript of lean-web, and ten libraries with 6 MB, React DOM, Three.js and Vue among them; TODO the files of test262 | conformance |
| FR3 | `def Minify.Syntax.Print.needsSpace`; `lake exe minify-check trees` (random views come back as they were: every operator in every place of the others, in heads of `for`, behind arrows and at the start of statements) | conformance |
| FR4 | `def Minify.Syntax.print`; `lake exe minify-check trees` | conformance |
| FR5 | `def Minify.Syntax.numberText`, `def Minify.Syntax.stringText`, tested by the two checks above; TODO `theorem Minify.Syntax.shortestNumber_value`, `theorem Minify.Syntax.shortestString_value` | proof |
| FR6 | TODO `lake exe minify-check names` | conformance |
| FR7 | TODO `theorem Minify.Syntax.check_sound` | proof |
| FR8 | TODO `lake exe lean-js-minifier --help` | integration |
| FR9 | TODO `lake exe minify-bench --syntax` | integration |

## Decision log

### DEC-1 — The parser decides, so the printer needs no proof

A proof that the printer's text parses to its tree would be a proof about the whole grammar of ECMA-262 and its lexer, for every tree. lean-web's parser is proved to give the only parse of a text; parsing the printed text and comparing is linear, and turns every mistake of the printer into an output that is not used, never into a wrong one. Coordinator's decision, Dec 31 2026.
