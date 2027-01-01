**ID**: `060-benchmarks-and-conformance` · **Created**: 2026-12-31 · **Status**: Draft · **Decider**: vjeux · **Owner**: bench · **Builds on**: spec 001, spec 040, spec 050

# Benchmarks and conformance

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

How small the output is against every other minifier, honestly measured, and the tests that look for what the proofs say cannot happen: an output that behaves differently. The theorem is the guarantee; these tests check that the theorem says what we think it says, and that the trusted base (lean-web's machine, its parser) agrees with the engines of browsers.

## Terms

- **Corpus**: the files that are measured, each pinned by URL and hash.
- **Whole program**: a file that is all the JavaScript of a page (spec 001 FR3). A library alone is not one: the page's other code reads its globals.
- **Competitor**: another minifier at a pinned version with pinned options.

## Requirements

- **FR1 — Two corpora.** The corpus MUST have:
  1. **Libraries**, as UMD or IIFE builds that set globals for the page: React and ReactDOM 18 (development builds), Vue 3, lodash, jQuery, D3, Moment, three.js, and the others of the published minification benchmarks (privatenumber/minification-benchmarks). They are measured with a **host vocabulary** (lean-web-facts spec 010 FR5 item 3, spec 030 FR9): the global names they export are read by the host, so they keep their names.
  2. **Whole programs**: complete applications, bundled with their dependencies into one script, from open-source projects (the TodoMVC implementations, applications built with React and Vue), pinned at a commit and built once. They are measured as closed worlds.
  Each file MUST be pinned in `bench/corpus.toml` by URL and SHA-256, fetched by `lake exe minify-bench fetch`, and never committed.
- **FR2 — Competitors.** Terser (defaults, and `--compress passes=3,toplevel --mangle toplevel` for whole programs), UglifyJS (same), esbuild (`--minify`), SWC (minify with defaults), Closure Compiler (`SIMPLE` and `ADVANCED`), each at a version pinned in `bench/competitors.toml`. For each file, the report MUST also say whether each competitor's output still behaves as the input (FR6): a competitor that is smaller by breaking the program is reported as broken, not as smaller.
- **FR3 — Three sizes.** Bytes, gzip (level 9) and brotli (quality 11), of each output; and the time and memory each minifier took.
- **FR4 — The report.** `lake exe minify-bench` MUST write `bench/results/<date>.md` with, for each file: its size, each competitor's sizes, ours, and the difference to the best competitor, losing rows first, then the totals. It MUST NOT leave out a file because it is losing, failing or slow: those come first.
- **FR5 — Every file of the corpus.** Every file MUST give an output; the time each pass took and why a pass left the input as it was (spec 040 FR5) are in the report.
- **FR6 — Behavior, tested.** `lake exe minify-check behavior` MUST run every file of the corpus that lean-web's runner can run, before and after minification, in lean-web's test host and in Node, and compare their observations (lean-web-facts spec 010 FR3). A difference in lean-web's run is a contradiction of the main theorem: it MUST be found and fixed in the trusted base or in the statement, and never by changing the test. A difference in Node alone is a difference between Node and lean-web: it goes to lean-web.
- **FR7 — Exactness tests.** `tests/exact/` MUST have programs that observe each thing of spec 001 FR8 (a function's source text, its `name` and `length`, the order of keys, `arguments`, a getter on a property that is read, a built-in that was replaced, a global read by its name through `globalThis`, a key computed from data), each in a version that the minifier must leave alone and one where the analysis can prove it is not observed. The test MUST check that the first is left alone and the second is minified.
- **FR8 — test262 as programs.** Every test of test262 that lean-web's runner passes MUST pass again after minification (each test file, with its harness, is a whole program).

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | TODO `bench/corpus.toml`; `lake exe minify-bench fetch --check` | integration |
| FR2 | TODO `bench/competitors.toml` | integration |
| FR3, FR4, FR5 | TODO `lake exe minify-bench` | integration |
| FR6 | TODO `lake exe minify-check behavior` | conformance |
| FR7 | TODO `lake exe minify-check exact` | conformance |
| FR8 | TODO `lake exe minify-check test262` | conformance |

## Decision log

### DEC-1 — Broken is not smaller

A minifier that removes what a program needs makes a smaller file. The comparison runs every output, and an output that behaves differently is reported as broken. Coordinator's decision, Dec 31 2026.
