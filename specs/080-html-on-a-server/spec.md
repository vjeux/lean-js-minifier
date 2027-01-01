**ID**: `080-html-on-a-server` · **Created**: 2027-01-01 · **Status**: Draft · **Decider**: vjeux · **Owner**: coordinator · **Builds on**: spec 001; lean-web-facts specs 010, 027, 028 and 030

# HTML on a server

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

On a server a React page is a function: it gets data and gives a text. Most of the time goes into React's way there, and not into the text. This spec says how a page gets by with less of React, then without it, and then without JavaScript, and what is proved on each of these steps: the same bytes for the same data.

## Terms

- **Page**: the component of a route, with everything that it renders.
- **React's script**: one classic script with the page, its data, and the real `react-dom/server` in the pinned version, which prints what `renderToString` gives.
- **Compiled script**: what the compiler in `server/` makes of the same page, with the same data. It prints its text, too.
- **Insides**: the content of an element. A page that is compiled by its insides is still rendered by React, which gets these as texts.

## Requirements

- **FR1 — Proved one by one.** A compiled script MUST be called proved only when `facts-check` has said that it prints what React's script prints, in each of the three engines. The compiler itself is not proved and not trusted.
- **FR2 — The pairs.** `tests/server` MUST have React's script for each page, each way to compile it, and for at least one page scripts with a mistake, which the check MUST refuse. `npm run pairs` MUST write all of them, and hold each to what its name says before it does.
- **FR3 — What the compiler doesn't know stays with React.** It MUST leave an element, a property, a hook or a component alone that it has no rule for, and say why. When React meets such a thing while the page runs, it MUST render that part itself.
- **FR4 — For any data.** A page that gets its data as a text from outside MUST be compared for every text: both scripts have the same unknown one (lean-web-facts spec 027 FR6), lists in it can have any length (spec 028 FR6), and the answer is that they print the same whatever it is. Until then a yes is for the data that is in the script, and the README MUST say so.
- **FR5 — One function in the middle.** For native code a page MUST be a function in Lean, from its data to bytes, and nothing else may be between the two theorems: that React's script prints these bytes (FR4), and that the native code writes them (FR6).
- **FR6 — Native code.** There MUST be a theorem that every run of the executable writes the bytes of FR5 for its data and ends, in a model of the processor and of Linux whose match with real ones is tested. The generator of the code need not be trusted: it is proved, or each of its outputs is checked.
- **FR7 — Measured first.** Each step MUST name what it gains for a whole request, beside what is proved of it.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `lake exe facts-check named tests/server/one-product.js tests/server/one-product/*.js`, and the same for the other pages | conformance |
| FR2 | `npm run pairs` in `server/`; the same command as for FR1 | integration |
| FR3 | `npm test` in `server/` | unit |
| FR4 | in `server/executable`, `lake exe facts-check named --page answers ../../tests/server/language.js ../../tests/server/language/*.js`, with React DOM as npm has it and a page that chooses by the text (`theorem Facts.Answers.same_for_every_answer` in lean-web-facts); `tests/server/greeting.js` there, with data as JSON and a small React; TODO a text that the page shows, which needs React DOM's escape function; TODO a list of any length | proof |
| FR5 | `def Executable.ScriptWrites` and `theorem Executable.make_correct` for a page whose data is fixed, where the function is a constant; `theorem Executable.makeAround_correct` for a page around one text that it reads, where the function is the escaped text between two fixed ones; `theorem Executable.makeFor_correct` for a page that chooses by its text, where the function is `Facts.Writes.Written.of`, and both sides are proved for every text. React's side for the page around a text: TODO | proof |
| FR6 | `theorem Executable.Program.correct` for every program of the small language; `theorem Executable.fixed_correct`, `theorem Executable.around_correct`, `theorem Executable.choice_correct`; `lake exe page-to-executable` with the scripts of `tests/server` and with `tests/server/hello`; TODO for data in JSON, with lists | proof |
| FR7 | `npm test` and `node request.js` in `server/`; `server/native` | integration |

## Decision log

### DEC-1 — Insides first

React around compiled insides is the way for a real app: it gains less than a page without React, and nothing changes for the browser, which still hydrates the page. Whole pages without React are for routes that never hydrate. Coordinator's decision, Jan 1 2027, on vjeux's question "Can you write a private gist for what'd you'd do I can send to them so their agents can build it?" about an app with TanStack Start.

### DEC-2 — A proof belongs to each output

vjeux, Jan 1 2027: "Just to be crystal clear, what you are doing is not just the compiler but also proving that the output behaves the same way as the original right?" Yes, and it's done for each output by the check, as for the minifier (spec 001): so a mistake of the compiler can't get a yes, and the compiler can change without a new proof.

### DEC-3 — Down to machine code through a function in Lean

vjeux, Jan 1 2027: "If I wanted to write directly to assembly so that it bypasses node, the js runtime, react... and prove that it does the same thing, how would you go about it?" With two theorems that meet at one function in Lean (FR5), so that neither has to know of the other: what JavaScript is stays on one side, and what a processor does on the other.

For the second one vjeux named the [x86 model of Rattle](https://github.com/anthropics/rattle/tree/main/x86-model) (Apache 2.0): processors and processes of Linux, in Lean, with a small compiler that is proved down to the bytes of its executables. It is a research preview that nobody maintains, so a copy of it is in `server/executable/third_party`, with what was changed for our version of Lean.

### DEC-4 — A small language, proved once

A page that reads its data has loops and conditions, and a proof about machine code for each page would be made again and again. So there is a small language between the function of FR5 and the machine code: `if`, `while`, registers, bytes of memory, `read`, `write` and `exit` (`Executable.Block`). Its compiler is proved for every program, down to the file that Linux loads (`Executable.Program.correct`). A page is then a program in it, put together from blocks that have theorems of their own, and nobody speaks of an address or a flag again. Coordinator's decision, Jan 1 2027, on what vjeux wrote of the runtime: "Please write it in a way that we can build a really good library for a lot of use cases down the line".
