import X86Demo.Proofs.Correct

/-!
# Programs that write a part of their own file

A program logic for the code that this package makes. It is adapted from `X86Demo/Proofs/Logic.lean` of Rattle's x86 model (Copyright 2026 Anthropic PBC), and has its license, the Apache License 2.0
(`third_party/x86-model/LICENSE`). The code there has a stack and writes one byte at a time. Here it has no stack, and writes any part of its file at once.
-/

namespace Executable

open X86 X86.User X86.User.Linux X86.User.WpEnv X86.Demo

/-- The file is in memory, where it can be read and run, and the trace is one of `out`. -/
structure Here (X : Setting) (out : Traces) (v : View interface State) : Prop where
  apart : v.kernel.space.Apart
  code : PointsTo v.kernel.space X.footprint v.mem .execute base X.file
  text : PointsTo v.kernel.space X.footprint v.mem .read base X.file
  trace : out v.trace

/-- Where the code begins that ends before the last `after` bytes of the file. -/
def address (X : Setting) (after : Nat) (code : Code) : U64 := .ofNat 64 (base + (X.file.length - after) - (assemble code).length)

/-- The file is the code `code` and then the last `after` bytes of it, behind something else. Each instruction has an encoding. -/
def At (X : Setting) (after : Nat) (code : Code) : Prop :=
  ∃ before behind, X.file = before ++ assemble code ++ behind ∧ behind.length = after ∧ code.all encodes = true

/-- Running from `code` meets the goal. -/
def Goes (X : Setting) (after : Nat) (code : Code) (g : Table Gpr U64) (out : Traces) : Prop :=
  At X after code → ∀ flags v, Here X out v → Halts X ⟨g, address X after code, flags⟩ v

variable {X : Setting} {after : Nat} {body rest : Code} {g : Table Gpr U64} {out : Traces} {flags : Flags} {i : Instr} {r src : Gpr} {w : U64} {v : View interface State}

theorem At.tail (h : At X after (i :: rest)) : At X after rest := by
  obtain ⟨before, behind, e, hb, all⟩ := h
  refine ⟨before ++ assemble [i], behind, ?_, hb, (Bool.and_eq_true_iff.1 all).2⟩
  rw [e, show assemble (i :: rest) = assemble [i] ++ assemble rest from by simp [assemble]]
  simp

theorem At.past (h : At X after (body ++ rest)) : At X after rest := by
  obtain ⟨before, behind, e, hb, all⟩ := h
  refine ⟨before ++ assemble body, behind, ?_, hb, (Bool.and_eq_true_iff.1 (List.all_append ▸ all)).2⟩
  rw [e, assemble_append]
  simp

theorem Here.fetches (m : Here X out v) (here : At X after (i :: rest)) :
    ∃ bytes, Fetches (fun _ _ _ => true) X.config X.footprint ⟨g, address X after (i :: rest), flags⟩ v bytes i (address X after rest) := by
  obtain ⟨before, behind, split, hb, all⟩ := here
  have ⟨bytes, encoded⟩ := Option.isSome_iff_exists.1 (Bool.and_eq_true_iff.1 all).1
  have decodes cpu : Decodes cpu bytes i := fun _ => encodePortablyDecodes _ _ _ _ (Encode.extends_baseline rfl) encoded
  have first : assemble (i :: rest) = bytes ++ assemble rest := by simp [assemble, encoded]
  rw [first] at split
  have length := congrArg List.length split
  simp only [List.length_append] at length
  have := X.small
  have part : (X.file.drop before.length).take bytes.length = bytes := by simp [split]
  have start : address X after (i :: rest) = Bits.ofNat 64 (base + before.length) := by
    rw [address, first, List.length_append]; congr 1; omega
  have next : address X after rest = Bits.ofNat 64 (base + before.length + bytes.length) := by
    rw [address]; congr 1; omega
  rw [start, next]
  exact ⟨_, .inCode m.code _ _ rfl (by omega) (by unfold base; omega) (part.symm ▸ decodes) fun _ _ _ => rfl⟩

theorem Here.compute (m : Here X out v) (here : At X after (i :: rest))
    (computes : ∀ onFault env saved,
      let s : WpEnv := ⟨X.config, v.kernel.space, X.footprint, onFault, env⟩
      Plain saved.user → s.Restarts ⟨saved, v.mem, false⟩ →
      s.Computes i ⟨g, address X after rest, flags⟩ ⟨saved, v.mem, false⟩ fun b m => Halts X b { v with mem := m }) :
    Halts X ⟨g, address X after (i :: rest), flags⟩ v :=
  Step.halts fun _ _ _ next => .compute (m.fetches here).choose_spec
    fun _ _ _ saved _ restarts r o now => (computes _ _ _ saved.user restarts r o now).mono
      fun _ _ _ ⟨saved, b, same, halts⟩ => ⟨saved, b, same, next _ _ halts⟩

namespace Goes

theorem sets {value : Table Gpr U64 → U64} (s : Sets i r value) (k : Goes X after rest (g.set r (value g)) out) : Goes X after (i :: rest) g out :=
  fun here _ v m => m.compute here fun _ _ _ _ _ => s _ _ _ _ fun f => k here.tail f v m

theorem movImm (k : Goes X after rest (g.set r w) out) : Goes X after (Demo.movImm r w :: rest) g out := sets .movImm k

theorem alu {op : Insn.AluOp} (k : Goes X after rest (g.set r (op.apply (g.get r) (g.get src))) out) : Goes X after (Demo.alu op r src :: rest) g out := sets (.alu op) k

/-- Test a register and jump to `target`. -/
theorem branch {cond : Insn.Cond} {offset : U64} {target : Code} {taken : Bool}
    (tests : ∀ f : Flags, f.zf = (g.get r == 0#64) → f.sf = (g.get r).msb → cond.holds f = taken)
    (there : At X after target) (jumps : address X after target = address X after rest + offset)
    (yes : taken = true → Goes X after target g out) (no : taken = false → Goes X after rest g out) :
    Goes X after (test r :: jumpIf cond offset :: rest) g out := by
  refine fun here _ v m => m.compute here fun _ _ _ _ _ => .testSelf fun f zf sf _ => m.compute here.tail fun _ _ _ _ _ => ?_
  have := X.small
  exact .jcc (jumps ▸ by simp [address, base]; omega) (fun e => jumps ▸ yes (tests f zf sf ▸ e) there f v m) fun e => no (tests f zf sf ▸ e) here.tail.tail f v m

theorem address_add (here : At X after (body ++ rest)) : address X after rest = address X after (body ++ rest) + codeSize body := by
  obtain ⟨before, behind, e, hb, _⟩ := here
  have := congrArg List.length e
  simp only [List.length_append, assemble_append] at this
  rw [address, address, codeSize, Bits.ofNat, ← BitVec.ofNat_add, assemble_append, List.length_append]
  exact congrArg _ (by omega)

theorem ifNegative (yes : (g.get r).msb = true → Goes X after (body ++ rest) g out) (no : (g.get r).msb = false → Goes X after rest g out) :
    Goes X after (Demo.ifNegative r body ++ rest) g out :=
  fun here => branch (taken := !(g.get r).msb) (fun _ _ sf => congrArg not sf) (At.past here.tail.tail) (address_add here.tail.tail) (by simpa using no) (by simpa using yes) here

theorem repeatUntilZero (short : codeSize (Demo.repeatUntilZero r body) = codeSize (body ++ [test r]) + 2)
    (k : ∀ tail, (∀ g out, (g.get r ≠ 0#64 → Goes X after (Demo.repeatUntilZero r body ++ rest) g out) → (g.get r = 0#64 → Goes X after rest g out) → Goes X after tail g out) →
      Goes X after (body ++ tail) g out) :
    Goes X after (Demo.repeatUntilZero r body ++ rest) g out := by
  intro here
  have back := address_add here
  have split : Demo.repeatUntilZero r body ++ rest = body ++ test r :: jumpIf _ _ :: rest := (List.append_assoc ..).trans (List.append_assoc ..)
  rw [split]
  refine k _ (fun g _ yes no => branch (taken := g.get r != 0#64) (fun _ zf _ => congrArg not zf) here ?_ (by simpa using yes) (by simpa using no)) (split ▸ here)
  rw [back, short, ← BitVec.sub_eq_add_neg, BitVec.add_sub_cancel]

/-- A write takes some of the bytes, and at least one. -/
theorem write {done bytes : List Byte} {start : Nat} (rax : g.get .rax = 1#64) (rdi : g.get .rdi = 1#64) (rsi : g.get .rsi = .ofNat 64 start)
    (rdx : g.get .rdx = .ofNat 64 bytes.length) (some : bytes ≠ []) (from_ : base ≤ start) (part : (X.file.drop (start - base)).take bytes.length = bytes)
    (inside : start - base + bytes.length ≤ X.file.length)
    (taken : ∀ g' n, 0 < n → n ≤ bytes.length → g'.get .rax = .ofNat 64 n → (∀ q u, g.get q = u → [.rax, .rcx, .r11].contains q = false → g'.get q = u) →
      Goes X after rest g' (Wrote (done ++ bytes.take n))) :
    Goes X after (syscall :: rest) g (Wrote done) := by
  have small := X.small
  have full : 0 < bytes.length := List.length_pos_iff.2 some
  have low : start < 2 ^ 64 := by unfold base at *; omega
  have count : (Bits.ofNat 64 bytes.length).toNat = bytes.length := Nat.mod_eq_of_lt (by omega)
  refine fun here _ v m => Step.halts fun _ _ _ next => ?_
  have ⟨writes, output⟩ := m.trace
  have buffer : PointsTo v.kernel.space X.footprint v.mem .read (Bits.ofNat 64 start).toNat bytes := by
    have := (m.text.drop (start - base)).take bytes.length
    rw [part] at this
    rwa [show (Bits.ofNat 64 start).toNat = base + (start - base) from (Nat.mod_eq_of_lt low).trans (by omega)]
  refine .write (fd := 1#64) (bytes := bytes) (m.fetches here).choose_spec ⟨rax, congrArg Param.int.truncate rdi, rsi, rdx, ?_⟩ rfl buffer count
    ⟨trivial, fun _ _ => ?_, fun _ _ _ => ⟨⟨1#64, [], none⟩, ⟨rfl, .inr full⟩, (), fun _ => ⟨rfl, rfl⟩⟩, ?_⟩
  · rw [show (Bits.ofNat 64 start).toNat = start from Nat.mod_eq_of_lt low]
    unfold base at *
    unfold taskSize pageBytes
    omega
  · have : transfers writeCalls 1#64 (.syscall .write [.value 1#64, .input bytes, .value (Bits.ofNat 64 bytes.length)] false) = true := by
      simp [transfers, isCallOn, writeCalls]; omega
    exact ⟨this, .inr this⟩
  intro reply sent ⟨_, _, _, allowed⟩
  have isOne : transfers writeCalls 1#64 (.syscall .write [.value 1#64, .input bytes, .value (Bits.ofNat 64 bytes.length)] false) = true := by
    simp [transfers, isCallOn, writeCalls]; omega
  have ⟨moved, quiet⟩ := allowed isOne
  have notZero : reply.result ≠ 0#64 ∧ isErrno reply.result = false := by simpa [movedNothing] using moved
  have most : reply.result.toNat ≤ bytes.length := sent.most.resolve_left (by simp [notZero.2])
  have least : 0 < reply.result.toNat := by
    rcases Nat.eq_zero_or_pos reply.result.toNat with e | e
    · exact absurd (BitVec.eq_of_toNat_eq e) notZero.1
    · exact e
  let after' := v.answered 0 _ reply
  have wrote : Wrote (done ++ bytes.take reply.result.toNat) after'.trace := by
    refine ⟨(all_note ..).trans (Bool.and_eq_true_iff.2 ⟨(all_note ..).trans (Bool.and_eq_true_iff.2 ⟨writes, isOne⟩), isOne⟩), ?_⟩
    refine output_answered.trans (congr (congrArg _ output) ?_)
    rw [taken_write, notZero.2]; rfl
  refine ⟨trivial, fun _ raised => (nomatch quiet.symm.trans raised), fun _ ⟨g', _, _⟩ back => next _ _ ?_⟩
  cases back.rip
  exact taken g' reply.result.toNat least most (back.rax.trans (BitVec.eq_of_toNat_eq (by simp)))
    (fun q u e h => back.kept e h) here.tail _ _ { m with trace := wrote }

theorem exit {status : U64} (good : ∀ trace, out trace → (goal X.text).post trace (.exited (status.slice 0 8))) : Goes X after (Demo.exit status ++ rest) g out :=
  movImm (movImm fun here _ _ m => Step.halts fun _ _ _ _ => .exit (m.fetches here).choose_spec rfl (good _ m.trace))

end Goes

end Executable
