**ID**: `010-observational-equivalence` · **Created**: 2026-12-31 · **Status**: Draft · **Decider**: vjeux · **Owner**: relate · **Builds on**: spec 001; lean-web spec 011 (machine), 014 (host), 015 (parser)

# Observational equivalence

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

What "the same exact observable behavior as per the ecma spec" means, as a definition in Lean that the main theorem uses (spec 001 FR2), and the general theorems that turn a relation between two runs of the machine into that equivalence. Everything here is about lean-web's machine and its observations; nothing defines what a JavaScript program does.

## Terms

- **Script run**: how a host runs the text of a script: a lowered program `P` with the host's algorithms linked in, the host's operations `H`, and a configuration of the machine in which the text is a value `.text s` that the host's algorithms will parse (`Minify.ScriptRun`, FR2). lean-web's test host is one (its `TestHost.RunScript` takes the text as an argument); the web host is another, once lean-web's runs pages.
- **Observation**: lean-web's `Host.Observation`: the effects log, the uncaught errors, the causes they mention, the final environment and how the run ended. `shown` takes the machine's step count out of it (FR3).
- **Behavior**: what a run with a given list of choices does: it ends in some way with an observation, or it runs for ever and logs effects and errors (FR4). A run whose choices are used up counts as one that ends.
- **Host contract**: what a host may do with the values it is given and the text it runs (FR5).
- **Equivalent**: FR6.
- **Simulation**: a relation between the configurations of two runs that the machine keeps, step by step, up to stuttering (FR7).

## Requirements

- **FR1 — The machine and nothing else.** Every definition here MUST be stated with lean-web's `Ecma.Machine.Step`, `Ecma.Machine.Runs` and `Ecma.Machine.step`. Its theorems MUST hold for lean-web's exact model (lean-web spec 012, `EcmaEngine`), and SHOULD hold for every model `M : Ecma.Model` that satisfies the laws, where the proof needs nothing but the laws (lean-web spec 011 DEC-2). The program is the lowered ES2026 with Annex B (`Ecma.Gen.Es2026.AnnexB.program`), linked with a host, as lean-web's runners make it, with lean-web's Annex B parser as its parser.
- **FR2 — Script runs.** `structure Minify.ScriptRun (M : Ecma.Model)` MUST have: the program `P` and host `H`; `start : Source → Config M H`, the configuration from which the host runs a script of that text (a list of UTF-16 code units); `observe : Config M H → Host.Observation`, which reads only the host's state. The text MUST appear in `start s` only as values `.text s`; the contract (FR5) says what the host's algorithms may do with them. lean-web's test host MUST be an instance: `Minify.Page.page p`, for each of lean-web's profiles `p`. Its `start` calls one algorithm, `Page.Main`, which does what `Run.Test262.runScript` does around a script: it makes the realm, runs the script, reports what the script threw, and runs the jobs that are left. A second instance, `Minify.Click.page p`, is a page that never ends: it has a button, and each click of a visitor is a choice of the run. It takes every step of the text: no algorithm is answered by one of lean-web's shortcuts (`Program.plain`), because the proofs of lean-web-facts spec 020 are about steps.
- **FR3 — Observations without the step count.** The number of steps the machine takes is not observable: a smaller program takes fewer of them. lean-web keeps effects and errors in two lists, each entry with the step it was logged at. `Minify.shown` MUST put them in one list, in the order of these steps, and drop the steps: which came first can be seen from outside, how many steps the machine took can't. It MUST keep everything else. Time that a program can read (clocks, timers, the order of events) comes from the host's choices (lean-web spec 014), which are the same in both runs.
- **FR4 — Behaviors.** For a configuration `c` and a list of choices `cs`:
  - `ScriptRun.Ends c cs how o`: the run from `c` with `cs` ends in the way `how` (the main algorithm returned, the machine stopped and why, or a choice is needed and none is left) and shows `o`;
  - `ScriptRun.Forever c cs`: the run never ends; then what counts is what it logs, `ScriptRun.logAfter`.
  A run that has used up its choices ends in this sense, so what can be seen whenever the environment is about to do something is compared, and finite lists say all there is to say about endless ones. The machine is deterministic (lean-web's `Run.deterministic`), so a configuration and a list of choices have one end at most (`theorem Minify.ScriptRun.Ends.unique`). A run that ends because the model gives up says nothing about the script: the script asks for something that isn't modeled, a step has no meaning, an assertion is false, or a limit is reached that has no error in the language. `ScriptRun.Known c` MUST say that no run from `c` ends so.
  `ScriptRun.SameBehavior c₁ c₂` MUST say that for every list of choices one ends in some way with an observation exactly when the other does with the same one, that one runs for ever exactly when the other does, and that then whatever one logs the other logs too, in the same order.
  `ScriptRun.Interchangeable c₁ c₂` MUST say both: the same behavior, and `Known`. A theorem about a minified script MUST use it. With `SameBehavior` alone, two scripts that fail in the same way for lack of a `document` would count as the same.
- **FR5 — The host contract.** `Minify.HostContract (S : ScriptRun M) : Prop` MUST state what every host does, and nothing a host may want to do beyond it:
  1. **The text is only parsed.** The only operation that a step applies to a value `.text s` that came from `start` is the parser's (`Exp.parse`), with the goal symbol `Script`, and taking the text of a Parse Node of its tree (`textOf`, for the algorithms of ECMA-262 that read it: identifiers, literals, the source text of functions). The host reads no hash, no length and no byte of it otherwise.
  2. **Time is a choice.** A host operation's answer does not depend on the step count it is given (lean-web's `HostOps.op` takes it), but for the `step` it writes into the ledger.
  3. **The host sees what it is given.** A host operation's answer depends only on its arguments, the part of the store that is reachable from them, from the global object and from the objects the host made itself, and its own state; it changes only that part; and it treats addresses only as identities, so that two stores related by lean-web-facts spec 020's relations (a renaming of addresses, and parts nobody can reach) give related answers.
  4. **Implementation-defined values do not read the source.** What the host or the model chooses where ECMA-262 leaves a choice to the implementation (the message of an error that the standard throws, the text of a built-in function) does not depend on the text of the script, its positions or its names.
  The test host MUST be proved to keep it (`theorem Minify.ScriptRun.test_contract`). Every item MUST be needed: a test shows, for each, a host that breaks it and two programs that the main theorem would call equivalent while that host tells them apart.
- **FR6 — Equivalence.** `def Minify.Equivalent (src out : M.Str) : Prop` MUST be: for every script run `S` that keeps the contract, `S.Interchangeable (S.start src) (S.start out)`, with `M` the exact model (and every lawful model where FR1 allows). It MUST be symmetric and transitive. It isn't reflexive: a script on which the model gives up is equivalent to nothing, and comes out as it is.
- **FR7 — From a simulation to equivalence.** `theorem Minify.Simulation.equivalent` MUST state: if a relation `R` between the configurations of two script runs relates their starts, relates configurations whose observations are equal up to time, and is kept by the machine — every step of the first, from related configurations, is matched by zero or more steps of the second that take the same choices and end in related configurations, with a measure that goes down when it is zero; and every end of the first by an end of the second — then the two texts behave the same for those script runs. Since both machines are deterministic, one direction suffices (`theorem Minify.Simulation.backward_of_forward`), as in CompCert's simulation diagrams. A lock-step version, which most transformations of spec 040 use, MUST be a corollary. A page that waits for one choice after the other has a version of its own, `ScriptRun.InStep`: a relation that holds again after each choice, where both runs come to the next place at which they wait and show the same there. `theorem Minify.ScriptRun.InStep.together` MUST state that the two runs then end in the same way with the same observation for every list of choices.
- **FR8 — What is not equal stays visible.** The definitions MUST NOT quotient away anything that a program can observe: the effects with their order and their causes, the uncaught errors with their names and messages, the final environment. A test MUST show two programs that differ only in each of these and are not equivalent.

- **FR9 — What a page doesn't know, it doesn't answer.** A page of this project is less than a browser. Where a script asks for something that a browser may have and the page has not, the run MUST stop, and a comparison MUST count that as no, and so MUST the statement of the theorem (FR4). It MUST NOT go on with *undefined*, or with the error that ECMA-262 has for a missing name: then two scripts that both fail there would count as the same, and a browser would tell them apart. A page MUST say what it still answers from a model of an engine. A page with timers or requests MUST NOT count a run as ended while one of them is pending: what comes of it would be missing from the comparison. The numbers that a host gives them are names, so scripts that start them in another order MUST be compared with these numbers renamed, in the choices and in the origins of the causes that a run shows.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | TODO `Minify/Semantics/` imports `Ecma.Machine` and no other semantics | integration |
| FR2 | `def Minify.Page.page`; `theorem Minify.Page.the_page_is_there` (its program has the algorithms that run a script); TODO `lake exe minify-check page` (scripts that show different things are told apart) | proof, conformance |
| FR3 | `theorem Minify.shown_effects` | proof |
| FR4 | `theorem Minify.ScriptRun.Ends.unique`, `def Minify.ScriptRun.Interchangeable`, `theorem Minify.ScriptRun.Interchangeable.known₂` | proof |
| FR5 | TODO `theorem Minify.ScriptRun.test_contract`; `Minify.Test.contract_items_needed` (one host and two programs for each item) | proof, unit |
| FR6 | TODO `Minify.Equivalent`, for every host that keeps the contract; for one host, `theorem Minify.ScriptRun.Interchangeable.symm`, `theorem Minify.ScriptRun.Interchangeable.trans` | proof |
| FR7 | `theorem Minify.ScriptRun.InStep.together`, `theorem Minify.ScriptRun.Together.interchangeable`; TODO `theorem Minify.Simulation.equivalent`, `theorem Minify.Simulation.backward_of_forward`, `theorem Minify.Simulation.lockstep_equivalent` | proof |
| FR8 | TODO `Minify.Test.observations_tell_apart` | unit |
| FR9 | `Minify.Page.globalMethods`, `Minify.Page.errorMethods`, `Minify.Page.ofTheVisitor`; `lake exe minify-check click` on `tests/click/toggle/other-unknown.js`; TODO `lake exe minify-check browser` (the scripts of `tests/browser` come out as they are) | conformance |

## Decision log

### DEC-1 — lean-web's observations, without the clock

lean-web defines what a run shows (`Host.Observation`: "every equivalence theorem and every differential test compares these and nothing else"), and this project uses that, but for the step at which each effect was logged: that is the machine's count of the standard's steps, which every minifier changes, and which no program can read. Coordinator's decision, Dec 31 2026.

### DEC-2 — The host is a parameter, with a contract

The theorem holds for every host that keeps the contract, and not for the test host alone, so that it holds for the web host when lean-web has one, without a new proof of any transformation: only the contract has to be proved of it. Each item of the contract is what a browser does: it parses the script and does not hash it after the page is loaded; its clock is not the machine's step count; it reads what it is given. Coordinator's decision, Dec 31 2026.
