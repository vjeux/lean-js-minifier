**ID**: `020-machine-relations` · **Created**: 2026-12-31 · **Status**: Draft · **Decider**: vjeux · **Owner**: relate · **Builds on**: spec 010; lean-web spec 011

# Relations between two runs of the machine

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Every transformation is proved by a relation between the configurations of two runs, the input's and the output's, that the machine keeps (spec 010 FR7). This spec is what those relations are made of, and the theorems about the whole machine that hold for all of them, proved once, by its instructions and primitives, so that a transformation's own proof is about what it changes and not about the rest of the standard.

One theorem needs to know nothing of how one script was made from the other:

- **Runs with unknowns** (FR8, FR9). What comes from outside is a variable: the time, a random number, what somebody typed. A run with such unknowns stands for every run with values in their place, as long as no step looks into one. Two scripts that show the same with the same unknowns behave the same.

Where the runs of the two scripts can't be compared, because they are too long or too many, two kinds of transformations need two kinds of theorems:

- **Renamings** change data that the machine only passes around and compares: the positions and the white space of the text, the names of bindings, the keys of some properties. Both runs take the same steps, one for one. What has to be shown is that no step looks at the renamed data in a way that tells the renaming: the facts of spec 030 say so.
- **Rewrites** change the tree: a call becomes the body of a function, an expression its value. The runs take different steps between points where they are in step again, and they allocate different Records on the way. What has to be shown is that the different steps end in related configurations, and that what one run allocated and nobody can reach makes no difference.

## Terms

- **Address renaming**: a partial bijection `β` between the addresses of the two stores. Two values are related under `β` when they are the same but for addresses, which `β` relates.
- **Roots**: the addresses a configuration can reach without the store: those in its frames' locals, its execution contexts, its agent, its host's state and the realm's intrinsics. **Reachable**: from the roots through the store.
- **Garbage**: the cells that are not reachable.
- **Renaming of data** (`Minify.Relate.Renaming`): a kind of data (positions of Parse Nodes and texts; Strings that are names of bindings; property keys of objects from some allocation sites), an injective map `π` on it, and, for each place in a configuration, whether the data there is renamed: the **marks**, which spec 030 computes.
- **Equivariant**: a primitive, an expression or an instruction is equivariant for a renaming when renamed inputs give renamed outputs: `f (π x) = π (f x)`.
- **Hole**: the place in a tree where a rewrite puts one subtree in the place of another.

## Requirements

- **FR1 — Address renamings and garbage.** `Minify.Relate` MUST define, for every model: the roots and reachability of a configuration; relatedness of values, cells, stores, frames and configurations under an address renaming `β` that relates every reachable address of the first to one of the second, and nothing else; and the host's states MUST be related by the host's own relation, which the contract (spec 010 FR5 item 3) provides.
- **FR2 — The machine does not see addresses or garbage.** `theorem Minify.Relate.step_related` MUST state: from configurations related under `β`, the machine's steps are related under some `β'` that extends `β` (for the new addresses), with the same choices and the same effects. It follows that two configurations that differ in addresses and in garbage have the same behavior (`theorem Minify.Relate.behavior_of_related`). This is the theorem that lean-web left out on purpose for its own collector (lean-web spec 011 DEC-5); a transformation that allocates differently needs it. It MUST be proved for every instruction and every primitive of the machine, and a new primitive in lean-web MUST fail the build until its case is proved (an exhaustive match, not a default). Until every case is, `Minify.proven` MUST say of a step whether it has a proof, and a comparison MUST count a step without one as no.
- **FR3 — Renamings.** `structure Minify.Relate.Renaming` MUST give the kind of data, `π` with its proof of injectivity, and the marks; `def Minify.Relate.renamed` the relation between configurations whose marked data is renamed by `π` and whose other data is the same (under an address renaming, FR1). For each primitive `p`, `Minify.Relate.Equivariant p ρ m` MUST say that, applied to inputs with marks `m`, it gives related outputs, with the marks of its output; and for each primitive the condition MUST be proved under which it holds (`theorem Minify.Relate.Prim.equivariant`). Comparisons of marked data with marked data, copying and storing hold always; comparisons with a constant hold when `π` keeps that constant; concatenation, conversion to a number and the like hold only on unmarked data. An instruction is equivariant when its primitives are.
- **FR4 — A renaming is a simulation when the facts say so.** `theorem Minify.Relate.renaming_simulation` MUST state: if every configuration reachable from the input's start (as the abstract interpreter's invariant says, spec 030 FR5) applies its primitives only under the conditions of FR3, then `renamed` is a lock-step simulation (spec 010 FR7), and the two texts are equivalent. Three renamings MUST be instances, with their own corollaries:
  1. **Text**: the positions of the nodes of two trees of the same shape, and the source texts of their nodes, which are renamed together (spec 040 T1, T2). Taking the text of a Parse Node (`textOf`) is equivariant on a node whose text is the same in both (a token that is printed as it was) and gives renamed text on the others.
  2. **Names of bindings**: the Strings that are the StringValue of identifiers of the bindings that are renamed (spec 040 T3).
  3. **Property keys**: the keys of the properties of objects from a set of allocation sites (spec 040 T4).
- **FR5 — Runs in pieces.** For rewrites, `Minify.Relate` MUST give the theorems that cut a run where a node is evaluated: from a configuration about to call a syntax-directed operation on node `n`, the run returns to the same frame with a Completion Record, or never returns (`theorem Minify.Relate.call_returns_or_not`); what happens there depends only on the frames above, the store and the host (`theorem Minify.Relate.frame_irrelevant`); and replacing that piece by another that returns a related Completion Record from a related store gives related configurations at the return (`theorem Minify.Relate.replace_piece`).
- **FR6 — Rules for what constructs do.** A rewrite's proof says what the steps of its two subtrees do. Such rules MUST be theorems about `Machine.Step` (lean-web spec 051 FR1: never axioms or hypotheses), stated for any configuration that is about to evaluate a node of that production and whose store satisfies the rule's side conditions, which are facts of spec 030 or properties of the realm's intrinsics. They SHOULD be written so that lean-web can take them for its program logic (lean-web spec 051 FR2), and MUST be about the program that the main theorem is about.
- **FR7 — Strength.** For each theorem of this spec, a test MUST show what it refuses: a primitive that looks at an address's number, one that reads a cell that is not reachable from its arguments, a renaming that is not injective, a piece that returns another value; each makes the theorem's statement false, or fails its proof.
- **FR8 — Unknowns.** An unknown MUST be a value of lean-web's machine, a Symbol, so that the machine's own functions run with it. A `Minify.Filling` says which Symbols are unknowns, which value of the language each of them is, and where each cell of the store really is. One without unknowns is a renaming of addresses, so what is proved here serves FR2, too. For every operation of the store, every primitive, every condition and every action of the machine a theorem MUST state: with unknowns it gives what it gives with the values in their place, for every filling. A step that would look into an unknown MUST stop with a fault of its own, of which nothing is said. A primitive without its theorem MUST be refused where it meets an unknown.
- **FR9 — Comparing runs with unknowns.** `theorem Minify.Unknown.step_filled` MUST lift FR8 to the machine's step, and `theorem Minify.Unknown.same_sound` MUST state: when the runs of two scripts with the same unknowns end and show the same, the scripts behave the same for every list of choices. Where a step needs to know something of an unknown (whether it is *true*, whether it is less than 10), the run MUST split into one run for each answer, and the two scripts MUST be compared under the same answers.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | TODO `def Minify.Relate.reachable`, `def Minify.Relate.Related`; `theorem Minify.Relate.related_refl` | proof |
| FR2 | `theorem Minify.plainStep_goes` (the steps that `Minify.proven` says yes to; what a `Filling` doesn't mention is garbage), `theorem Minify.follow_sound`, `theorem Minify.Under.comp`; TODO the other steps, `theorem Minify.Relate.behavior_of_related`; TODO the match on primitives has no default case | proof |
| FR3 | TODO `theorem Minify.Relate.Prim.equivariant` (one case per primitive) | proof |
| FR4 | TODO `theorem Minify.Relate.renaming_simulation`; `theorem Minify.Relate.text_renaming`, `theorem Minify.Relate.name_renaming`, `theorem Minify.Relate.key_renaming` | proof |
| FR5 | TODO `theorem Minify.Relate.call_returns_or_not`, `theorem Minify.Relate.frame_irrelevant`, `theorem Minify.Relate.replace_piece` | proof |
| FR6 | TODO `theorem Minify.Rules.*`, each used by a transformation of spec 040 | proof |
| FR7 | TODO `Minify.Test.relations_refuse` | unit |
| FR8 | `theorem Minify.Exact.fills` (the store); `theorem Minify.Prims.*` (one for each primitive that has it, listed by `Minify.carries?`); without unknowns also `theorem Minify.eval_alike`, `theorem Minify.test_alike`, `theorem Minify.act_alike`; TODO the other primitives, and conditions and actions with unknowns | proof |
| FR9 | TODO `theorem Minify.Unknown.step_filled`, `theorem Minify.Unknown.same_sound` | proof |

## Decision log

### DEC-1 — Proved for the machine, once

Each relation is proved by the machine's instructions and primitives, not by JavaScript's constructs: there are about as many primitives as constructs, but a construct runs hundreds of the standard's steps, through algorithms that lean-web may amend, while a primitive is one Lean function. A proof by primitives holds for every algorithm of the program, those of the host included. Coordinator's decision, Dec 31 2026.

### DEC-3 — Compare runs before relating transformations

The first plan was one simulation proof for each kind of transformation, the text first. Runs with unknowns come before that: one soundness proof covers every transformation at once, the search may try anything, and the machine itself says what each script does. Relations stay for what can't be run to its end. Coordinator's decision, Dec 31 2026.

### DEC-2 — Marks come from the abstract interpreter

Which data is renamed is not a property of a value (a String that is a name of a binding is a String) but of where it came from. So the relation carries marks for each place, and the abstract interpreter computes them, with the same soundness theorem as every other fact. Coordinator's decision, Dec 31 2026.
