# A model of x86 processors and of Linux

`x86-model` is the folder of that name in [Rattle](https://github.com/anthropics/rattle), Copyright 2026 Anthropic PBC, from commit `3237c1496bb7566637d2bacf51c67d8c984d4e56` of Dec 17 2026. It has the Apache License 2.0 ([LICENSE](x86-model/LICENSE), [NOTICE](x86-model/NOTICE)), and parts of it have terms of their own, which the files `NOTICE` in [x86](x86-model/x86/NOTICE) and [x86-user](x86-model/x86-user/NOTICE) name and `x86-model/third_party` has.

It is a research preview that its authors don't maintain, so the copy is pinned here.

**Left out:** the versions of everything in AnTT, the runner `x86-run`, the examples, and the scripts that build them.

**Changed**, each with a note at its head, for Lean 4.37.1, which the rest of this repository uses:

- `x86/lean/X86/Proofs/Proved.lean`, which looks for holes in the proofs
- `x86-user/lean/X86User/Linux/External/Special.lean`
- `x86-demo/X86Demo/ProofInfra/Proofs/Calls.lean` and `x86-demo/X86Demo/Proofs/Instructions.lean`
- the three files `lean-toolchain`

**What it says of itself:** whether real processors and Linux do what the model says is tested, and not proved. [x86/docs/CLAIM.md](x86-model/x86/docs/CLAIM.md) and [x86-user/docs/CLAIM.md](x86-model/x86-user/docs/CLAIM.md) have the two claims, and all that they take for granted.
