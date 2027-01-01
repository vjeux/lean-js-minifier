**ID**: `030-abstract-interpreter` · **Created**: 2026-12-31 · **Status**: Draft · **Decider**: vjeux · **Owner**: absint · **Builds on**: spec 010, lean-web-facts spec 020; lean-web spec 011, spec 052

# An abstract interpreter of the machine

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

The facts that the transformations need are statements about every run of the program: no run ever calls `Function.prototype.toString` on one of its functions, no run reads the key `name` of these objects, this call always calls that function, this branch is never taken. They come from one analysis: an abstract interpreter of lean-web's machine itself. It runs the program's lowered algorithms, those of ECMA-262 and of the host, on abstract configurations that stand for sets of concrete ones, until nothing new is reached. Its soundness is proved once, by the machine's instructions and primitives (lean-web-facts spec 020 DEC-1), so it holds for every construct, every built-in, every getter and every coercion, without a rule written for any of them: they are all steps of the standard.

The search for the invariant is not trusted. A checker, which is proved, takes what the search found and verifies that it is an invariant: it holds at the start, and every abstract step from it stays in it. A fact is then a property of the invariant, with a proof that it holds of every configuration the invariant stands for.

lean-web plans an effect analysis that is proved sound once (lean-web spec 052, DEC-1); this one is of the same kind, and SHOULD be written so that lean-web can use it.

## Terms

- **Abstract value**: a set of values of the machine, as data: for each kind of value (spec 011 `Val`), what is known of it. Booleans as subsets; Strings as a set of at most `n` Strings or any String, with marks (lean-web-facts spec 020 FR3); Numbers as a set of at most `n` Numbers, an interval, or any Number, with whether NaN and -0 are possible; addresses as sets of abstract addresses; Parse Nodes as sets of nodes of the program's tree, which is finite; algorithms and enums as sets; Completion Records as their parts.
- **Abstract address**: an allocation site with a context: the instruction that allocated (algorithm, step) and as much of what called it as the context policy keeps (FR4). A **singleton** abstract address stands for at most one concrete address in any configuration the invariant stands for.
- **Abstract store**: for each abstract address, what its cells can hold: the fields of a Record, the properties of an object by abstract key with their attributes, the elements of a List, the internal slots.
- **Abstract configuration**: abstract frames, the abstract store, and what is known of the host's state.
- **γ** (concretization): the set of concrete configurations an abstract one stands for.
- **Invariant**: a set of abstract configurations whose γ contains the start and is closed under the machine's steps.
- **Fact**: a function from an invariant to a statement about the program, with a theorem that the statement holds of every reachable configuration (FR7).

## Requirements

- **FR1 — Of the machine, by its instructions.** The abstract step MUST be defined by cases on the machine's instructions and expressions (lean-web `Ecma.Machine.Instr`, `Exp`, `Test`) and on its primitives (`Prim`), with an exhaustive match, so that a new instruction or primitive of lean-web fails the build until it has its abstract case and its proof. No case MAY look at which algorithm of the standard is running in order to apply knowledge about JavaScript, except through a summary that is proved (FR6).
- **FR2 — Soundness, once.** `theorem Minify.Absint.step_sound` MUST state: for every abstract configuration `a` and every concrete `c ∈ γ a`, every successor of `c` by `Machine.Step` (with any choice the host allows) is in `γ` of one of the abstract successors of `a`. It MUST be proved for every model that satisfies the laws and every host that keeps the contract (spec 010 FR5).
- **FR3 — Abstract values that can say no.** Every abstract domain MUST have a join, an order and a γ with the theorems that the join is an upper bound and the order is monotone for γ. The domains MUST be precise enough for the facts of FR7 on the corpus of spec 060: Strings as finite sets (so that property keys that are constants stay known), Numbers as finite sets and intervals (so that indices and lengths stay known), and abstract addresses with singletons, which allow strong updates (a write to a singleton replaces what was there).
- **FR4 — A policy for contexts, proved for any policy.** How much of the calls an abstract address and an abstract frame keep (none, the last `k` calls of JavaScript functions, the last `k` calls of algorithms, the object a method is called on) MUST be a parameter, and soundness MUST hold for every policy, as for abstract abstract machines (Van Horn and Might, "Abstracting Abstract Machines", 2010). Frames MUST be kept in the abstract store at addresses of their own (continuations), so that the set of abstract configurations is finite, or the abstract interpreter MUST match calls with returns by summaries; whichever is used, the soundness theorem is the same.
- **FR5 — Untrusted search, proved checker.** Finding the invariant (the order of the work, widening, which contexts to keep, when to give up precision) MUST be outside the trusted part. `def Minify.Absint.check : Program → Source → Invariant → Bool` MUST be proved: `theorem Minify.Absint.check_sound` says that when it says `true`, every configuration reachable from the script run's start, for every stream of choices, is in `γ` of the invariant. The checker MUST run in time and memory that grow with the size of the invariant times the cost of one abstract step, and MUST be fast enough to run inside every pass (spec 001 FR7).
- **FR6 — Summaries of algorithms, proved.** Where an algorithm of the standard is called very often (ToNumber, OrdinaryGet, GetValue, the Evaluation of an identifier), the abstract interpreter MAY answer a call from a summary instead of running its steps, as lean-web's machine does with its shortcuts (lean-web spec 011 DEC-9): each summary is a function on abstract arguments and stores, with a theorem that every concrete run of the algorithm's steps from configurations in its arguments' γ ends in its answer's γ, or does not end. A summary that is not proved MUST NOT be used.
- **FR7 — The facts.** Each fact MUST be a function of the invariant with a theorem about every reachable configuration, and the transformations of spec 040 MUST take their hypotheses only from these. At least:
  1. `sourceTextUnread`: no step reads the [[SourceText]] of a function object of the program (`Function.prototype.toString`, and anything else that reads the slot), or only of the functions in a given set;
  2. `keysRead`: for each abstract address, the property keys that steps read, write, test, delete or list on it, and whether a key that is not known is used;
  3. `reachesHost`: the abstract addresses that the host can reach (spec 010 FR5 item 3): those it is given, those reachable from the global object, and those reachable from them;
  4. `marks`: for a renaming (lean-web-facts spec 020 FR3), the places that hold renamed data, and that every primitive is applied to them only under its condition of equivariance;
  5. `callees`: for each call of the program, the functions it can call;
  6. `values`: for each node of the program that is evaluated, the values its Evaluation can return, and whether it can throw;
  7. `neverRuns`: the nodes of the program that are never evaluated;
  8. `effects`: for each node, whether its Evaluation can change a cell that is reachable afterwards, call the host, or not return (the last is not decided by this analysis; spec 040 says how a transformation that removes code knows it returns).
- **FR8 — The start is exact.** The abstract start MUST be the abstraction of the concrete start: lean-web's machine creates the realm with the standard's steps (lean-web spec 011 FR11), and the abstract interpreter MUST begin from that store, so that every intrinsic, every property of `Array.prototype` and every attribute is known exactly until a step changes it.
- **FR9 — The host, as code it cannot see.** A host operation (lean-web `HostOps.op`) MUST be abstracted by what the contract allows it (spec 010 FR5): it may read and change what it can reach, call any function it can reach with any arguments it can make, and answer with any value it can reach or make. A host's algorithms in the program are run like the standard's. An operation of the host MAY have a narrower description (which arguments it lists the keys of, which keys it reads, which functions it calls), when that description is part of the host's contract and proved of it.
- **FR10 — Measured.** `lake exe minify-bench --analysis` MUST report, for each file of the corpus, the time and memory of the search and of the checker, the size of the invariant, and the precision of each fact (the share of property keys that stay known, of calls with one callee, of nodes with a known value). A change to the analysis MUST NOT make a fact less precise on the corpus without saying so.
- **FR11 — Tested against runs.** For every program of spec 060's corpora that lean-web's runner can run, every configuration of the concrete run MUST be in `γ` of the invariant (`lake exe minify-check absint`); this is a test of the implementation that the theorem makes redundant, and it MUST be run by every landing that changes the analysis, so that a wrong definition of γ shows before a proof is attempted.

- **FR12 — Runs that end.** A script that takes nothing from outside has one run, whatever the choices. Two such scripts behave the same when both runs end and show the same, and `ScriptRun.sameRun` MUST decide that by running them. `theorem Minify.ScriptRun.sameRun_sound` MUST state that what it says yes to behaves the same for every list of choices. It asks nothing about how one script was made from the other, so any rewrite MAY be tried without a theorem of its own. A run that asks for a choice, that stops, or that doesn't end within the budget MUST count as no.
- **FR13 — Pages that wait.** A page that waits for its visitor never ends, so there is no last configuration to compare. A **certificate** for two scripts lists states of the page: what each of the scripts has in memory while the page waits, without the cells that nothing leads to, and the state that a click leads to. `Minify.Click.verify` MUST check it by running the machine from each state, once with each choice, until the page waits again. On the way both scripts MUST show the same, and what they have in memory then MUST be the next state of the list, up to addresses and garbage: a table that comes with the certificate says where each cell is, and the check compares the cells. A state MAY have unknowns in it, such as a count that is some Number, and then stands for the page with every value of the right shape there. What the scripts compute of them on the way are terms (lean-web-facts spec 025 FR4): both MUST show the same terms, and the next state's unknowns MUST be the same terms for both. `theorem Minify.Click.verify_sound` MUST state that two scripts whose start leads to a state of such a list can stand for each other, however many choices there are. Whoever makes the certificate is not trusted. A step without a proof (lean-web-facts spec 020 FR2), a run that stops, and a page that comes to no state of the list MUST count as no.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | TODO the abstract step's matches have no default case | integration |
| FR2 | TODO `theorem Minify.Absint.step_sound` | proof |
| FR3 | TODO `theorem Minify.Absint.join_upper`, `theorem Minify.Absint.le_gamma` for each domain | proof |
| FR4 | TODO `theorem Minify.Absint.step_sound` takes the policy as an argument | proof |
| FR5 | TODO `theorem Minify.Absint.check_sound` | proof |
| FR6 | TODO `theorem Minify.Absint.Summary.sound` for each summary | proof |
| FR7 | TODO `theorem Minify.Absint.Facts.sourceTextUnread_sound`, `.keysRead_sound`, `.reachesHost_sound`, `.marks_sound`, `.callees_sound`, `.values_sound`, `.neverRuns_sound`, `.effects_sound` | proof |
| FR8 | TODO `theorem Minify.Absint.start_exact` | proof |
| FR9 | TODO `theorem Minify.Absint.host_sound` | proof |
| FR10 | TODO `lake exe minify-bench --analysis` | integration |
| FR11 | TODO `lake exe minify-check absint` | conformance |
| FR12 | `theorem Minify.ScriptRun.sameRun_sound`, `theorem Minify.Page.check_sound` | proof |
| FR13 | `theorem Minify.Click.verify_sound`, `theorem Minify.Click.minify_correct`; `lake exe minify-check click tests/click/toggle.js tests/click/toggle/*.js` (it says yes to the same switch written in another way, and no to one that shows its difference at the second click, one that does at the fourth, one that writes twice, one that throws, one that doesn't listen, and one that asks for what the page doesn't know); `lake exe minify-check click tests/click/counter.js tests/click/counter/*.js` (yes to the same counter written shorter, with a template literal, with arrow functions, and with its text in other pieces, and no to one that adds 2, one with another text, one with a space more, one that differs at the tenth click, one that differs after 9007199254740991 clicks, and one whose count becomes a String) | proof, conformance |

## Decision log

### DEC-1 — The machine, not a model of JavaScript

An analysis written for JavaScript's constructs needs a rule for each, and each rule is right only as far as its author read the standard. This one runs the standard's own steps on abstract values, so the only rules are those of the machine's instructions and primitives, and what it says about `a.b` takes into account every getter, Proxy and prototype that the standard does. The cost is speed: each construct is hundreds of steps. Summaries (FR6) and the checker's speed (FR5) are how that is paid for. Coordinator's decision, Dec 31 2026, from vjeux's "use whole machine proofs" (spec 001 DEC-2).

### DEC-2 — Check the invariant, do not prove the search

A fixpoint search with widening and heuristics is hard to prove and changes often. A checker of invariants is small, and its proof does not change when the search does. Coordinator's decision, Dec 31 2026.
