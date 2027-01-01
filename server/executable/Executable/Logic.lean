import Executable.World
import X86Demo.Proofs.Correct

/-!
# Programs and how they run

A program logic for the code that this package makes. It is adapted from `X86Demo/Proofs/Logic.lean` of Rattle's x86 model (Copyright 2026 Anthropic PBC), and has its license, the Apache License 2.0
(`third_party/x86-model/LICENSE`).

The code is the end of its file. In memory there is the file, which can be read and run, and behind it, from `roomStart` on, a place for data that can be read and written. What a program sees and changes
is a `Now`: the registers, those data, how much it has read and what it has written. `Goes X code σ` says that from there on, whatever Linux and the processor choose, the process comes to a good end.
There is one rule for each instruction. `Block.lean` has the language in which programs are written.
-/

namespace Executable

open X86 X86.User X86.User.Linux X86.User.WpEnv X86.Demo

/-- Where the data begin that a program can change. Code is shorter when it speaks of addresses below 2³¹. -/
abbrev roomStart : Nat := 0x40000000

/-- What is fixed during a run. -/
structure Setting where
  config : UserConfig
  scope : Scope
  footprint : Footprint
  file : List Byte
  /-- how many bytes the program can change -/
  room : Nat
  /-- what comes from standard input, if anything is known of it -/
  input : Option (List Byte)
  /-- a good end: what has happened until then, and how the process ends -/
  good : List (Event interface) → ExitStatus → Prop
  small : base + file.length ≤ roomStart
  short : roomStart + room ≤ 2 ^ 46

variable (X : Setting)

/-! ## Runs that end -/

def goal : TraceSpec interface := ⟨fun _ => True, X.good, False⟩

/-- One instruction leads to `Q`, or ends the process well. -/
def Step (a : IntRegs) (v : View interface State) (Q : IntRegs → View interface State → Prop) : Prop :=
  ∀ σ (p : Program σ) x, (∀ b w, Q b w → p.After x b w) → p.Steps (fun _ _ _ => true) X.config X.footprint (.talks X.input) (goal X) 0 x a v

/-- A tree of steps, each branch of which ends. -/
inductive Plan : IntRegs → View interface State → Type
  | step {a v} (Q) (now : Step X a v Q) (next : ∀ b w, Q b w → Plan b w) : Plan a v

def Halts (a : IntRegs) (v : View interface State) : Prop := Nonempty (Plan X a v)

def plans : Program (Σ a v, Plan X a v) where
  scope := X.scope
  At x a v := x.1 = a ∧ x.2.1 = v
  Next | ⟨_, _, .step _ _ next⟩, y => ∃ b w q, y = ⟨b, w, next b w q⟩

variable {X} {a : IntRegs} {v : View interface State}

theorem Step.halts (now : Step X a v (Halts X)) : Halts X a v := ⟨.step _ now fun _ _ => Classical.choice⟩

theorem Plan.ends (p : Plan X a v) : ((plans X).plan 0).Ends ⟨a, v, p⟩ := by
  induction p with
  | step _ _ _ ih => exact .step fun _ ⟨_, _, _, e⟩ => e ▸ ih ..

theorem Halts.total {u} {s : UserMachine interface State} (halts : Halts X (intRegs u) v) (valid : X.footprint.Valid) (alone : Alone X.footprint ⟨s, X.input.getD [], []⟩ 0 v)
    (ready : s.threads.get 0 = .ready u) (plain : Plain u) (idle : v.kernel.Plain 0) :
    Total x86Isa X.config X.scope.linux (.talks X.input) ⟨s, X.input.getD [], []⟩ fun _ => X.good := by
  have ⟨p⟩ := halts
  refine (adequate _ _ _ _ (isaWithin fun _ _ _ => true) X.config _ (plans X).scope.linux (.talks X.input) (goal X) ((plans X).plan 0) _ 0 ⟨_, _, p⟩ u v
    (Program.follows valid (.of_still (fun _ _ _ _ => id) fun _ _ => rfl) ?_) alone ready ⟨plain, idle, rfl, rfl⟩ trivial ⟨0, _, rfl, .start⟩).2.2 id p.ends
  rintro ⟨_, _, _, now, next⟩ _ _ ⟨rfl, rfl⟩
  exact now _ _ _ fun b w q => ⟨⟨b, w, next b w q⟩, ⟨_, _, _, rfl⟩, rfl, rfl⟩

/-! ## What a program sees -/

/-- What a program sees and changes. -/
structure Now where
  regs : Table Gpr U64
  /-- the byte at `roomStart + i` -/
  room : Nat → Byte
  /-- how many bytes of the input it has read -/
  read : Nat
  /-- what it has written to standard output -/
  written : List Byte

def Now.set (σ : Now) (r : Gpr) (w : U64) : Now := { σ with regs := σ.regs.set r w }

/-- The byte at an address, in the file or in the room. -/
def Setting.byteAt (X : Setting) (room : Nat → Byte) (a : Nat) : Option Byte :=
  if base ≤ a ∧ a < base + X.file.length then X.file[a - base]? else if roomStart ≤ a ∧ a < roomStart + X.room then some (room (a - roomStart)) else none

/-- Some bytes from a place on. -/
def fill (room : Nat → Byte) (at_ : Nat) (bytes : List Byte) : Nat → Byte := fun i => if at_ ≤ i then (bytes[i - at_]?).getD (room i) else room i

/-- What Linux asks of a call that reads into the room: no filter forbids it, standard input isn't known to be closed, and no page of the room waits to be given back. -/
structure MayRead (X : Setting) (x : State) : Prop where
  open_ : x.Has 0 0
  passes : (x.task 0).seccomp.Passes .read
  kept : ∀ start count : U64, roomStart ≤ start.toNat → start.toNat + count.toNat ≤ roomStart + X.room → x.freedUnder (Linux.room start count) = []

variable (X) in
/-- The process is where `σ` says. -/
structure Here (σ : Now) (v : View interface State) : Prop where
  apart : v.kernel.space.Apart
  code : PointsTo v.kernel.space X.footprint v.mem .execute base X.file
  text : PointsTo v.kernel.space X.footprint v.mem .read base X.file
  room : ∀ kind ∈ [AccessKind.read, .write], PointsTo v.kernel.space X.footprint v.mem kind roomStart ((List.range X.room).map σ.room)
  told : Told X.input.isSome σ.read σ.written v.trace
  input : X.input.isSome = true → MayRead X v.kernel

/-- The address of code at the end of the file. -/
def Setting.address (X : Setting) (code : Code) : U64 := .ofNat 64 (base + X.file.length - (assemble code).length)

/-- The code ends the file, and each of its instructions has an encoding. -/
def Setting.EndsWith (X : Setting) (code : Code) : Prop := assemble code <:+ X.file ∧ code.all encodes = true

variable (X) in
/-- From `code`, the rest of the file, the process comes to a good end. -/
def Goes (code : Code) (σ : Now) : Prop := X.EndsWith code → ∀ flags v, Here X σ v → Halts X ⟨σ.regs, X.address code, flags⟩ v

variable {body rest : Code} {σ : Now} {flags : Flags} {i : Instr} {r src : Gpr} {w : U64}

theorem Setting.EndsWith.after (here : X.EndsWith (body ++ rest)) : X.EndsWith rest :=
  ⟨(List.suffix_append ..).trans (assemble_append ▸ here.1), (Bool.and_eq_true_iff.1 (List.all_append ▸ here.2)).2⟩

theorem Setting.EndsWith.tail (here : X.EndsWith (i :: rest)) : X.EndsWith rest := after (body := [i]) here

theorem Here.fetches (m : Here X σ v) (here : X.EndsWith (i :: rest)) :
    ∃ bytes, Fetches (fun _ _ _ => true) X.config X.footprint ⟨σ.regs, X.address (i :: rest), flags⟩ v bytes i (X.address rest) := by
  have ⟨bytes, encoded⟩ := Option.isSome_iff_exists.1 (Bool.and_eq_true_iff.1 here.2).1
  have decodes cpu : Decodes cpu bytes i := fun _ => encodePortablyDecodes _ _ _ _ (Encode.extends_baseline rfl) encoded
  have first : assemble (i :: rest) = bytes ++ assemble rest := by simp [assemble, encoded]
  have ⟨before, split⟩ := first ▸ here.1
  have length := congrArg List.length split
  simp only [List.length_append] at length
  have := X.small
  have part : (X.file.drop before.length).take bytes.length = bytes := by simp [← split]
  rw [Setting.address, Setting.address, first, List.length_append, show base + X.file.length - (assemble rest).length = base + before.length + bytes.length by omega]
  exact ⟨_, .inCode m.code _ _ (congrArg (Bits.ofNat 64) (by omega)) (by omega) (by unfold roomStart at this; omega) (part.symm ▸ decodes) fun _ _ _ => rfl⟩

theorem Here.compute (m : Here X σ v) (here : X.EndsWith (i :: rest))
    (computes : ∀ onFault env saved,
      let s : WpEnv := ⟨X.config, v.kernel.space, X.footprint, onFault, env⟩
      Plain saved.user → s.Restarts ⟨saved, v.mem, false⟩ →
      s.Computes i ⟨σ.regs, X.address rest, flags⟩ ⟨saved, v.mem, false⟩ fun b m => Halts X b { v with mem := m }) :
    Halts X ⟨σ.regs, X.address (i :: rest), flags⟩ v :=
  Step.halts fun _ _ _ after => .compute (m.fetches here).choose_spec
    fun _ _ _ saved _ restarts r o now => (computes _ _ _ saved.user restarts r o now).mono
      fun _ _ _ ⟨saved, b, same, halts⟩ => ⟨saved, b, same, after _ _ halts⟩

theorem Here.keep (m : Here X σ v) (r : Gpr) (w : U64) : Here X (σ.set r w) v := { m with }

/-! ## Memory -/

theorem byteAt_low {room : Nat → Byte} {a : Nat} {b : Byte} (h : X.byteAt room a = some b) : a < 2 ^ 46 := by
  have := X.small
  have := X.short
  unfold Setting.byteAt at h
  unfold roomStart at *
  repeat' split at h
  · omega
  · omega
  · cases h

/-- What a program sees is there. -/
theorem Here.reads (m : Here X σ v) {a : Nat} {bytes : List Byte} (there : ∀ i b, bytes[i]? = some b → X.byteAt σ.room (a + i) = some b) :
    PointsTo v.kernel.space X.footprint v.mem .read a bytes := by
  refine ⟨fun i b found => ?_⟩
  have h := there i b found
  unfold Setting.byteAt at h
  repeat' split at h
  · next inside =>
    have := m.text.byte (a + i - base) b h
    rwa [show base + (a + i - base) = a + i by omega] at this
  · next inside =>
    have := (m.room .read (.head _)).byte (a + i - roomStart) b (by
      rw [List.getElem?_map, List.getElem?_range (by omega), Option.map_some]; exact h)
    rwa [show roomStart + (a + i - roomStart) = a + i by omega] at this
  · cases h

theorem Here.own (m : Here X σ v) {at_ size : Nat} (inside : at_ + size ≤ X.room) :
    PointsTo v.kernel.space X.footprint v.mem .write (roomStart + at_) ((List.range size).map fun i => σ.room (at_ + i)) := by
  refine ⟨fun i b found => ?_⟩
  have ⟨short, value⟩ := List.getElem?_eq_some_iff.1 found
  simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range] at short value
  rw [Nat.add_assoc]
  exact (m.room .write (.tail _ (.head _))).byte (at_ + i) b (by rw [List.getElem?_map, List.getElem?_range (by omega), Option.map_some, value])

/-- A store into the room. -/
theorem Here.stores (m : Here X σ v) {at_ : Nat} {bytes : List Byte} (inside : at_ + bytes.length ≤ X.room) :
    Here X { σ with room := fill σ.room at_ bytes } { v with mem := v.kernel.space.store v.mem (roomStart + at_) bytes } := by
  have small := X.small
  have outside : base + X.file.length ≤ roomStart + at_ := by omega
  refine ⟨m.apart, m.code.store_outside m.apart (.inl outside), m.text.store_outside m.apart (.inl outside), fun kind use => ?_, m.told, m.input⟩
  have room := m.room kind use
  have writable := (m.room .write (.tail _ (.head _))).drop at_
  have stored := (room.drop at_).store (bytes := bytes) writable m.apart (by simp; omega)
  have first := (room.take at_).store_outside (start := roomStart + at_) (more := bytes) (m := v.mem) m.apart (.inl (by simp; omega))
  have length : (((List.range X.room).map σ.room).take at_).length = at_ := by simp; omega
  have whole := first.append (more := bytes ++ (((List.range X.room).map σ.room).drop at_).drop bytes.length) (by rw [length]; exact stored)
  have same : ((List.range X.room).map σ.room).take at_ ++ (bytes ++ (((List.range X.room).map σ.room).drop at_).drop bytes.length) = (List.range X.room).map (fill σ.room at_ bytes) := by
    apply List.ext_getElem?
    intro k
    by_cases inRoom : k < X.room
    · rw [List.getElem?_map, List.getElem?_range inRoom, Option.map_some]
      by_cases before : k < at_
      · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt before, List.getElem?_map, List.getElem?_range inRoom, Option.map_some]
        simp [fill, show ¬ at_ ≤ k by omega]
      · rw [List.getElem?_append_right (by omega), length]
        by_cases within : k - at_ < bytes.length
        · rw [List.getElem?_append_left within]
          simp [fill, show at_ ≤ k by omega, List.getElem?_eq_getElem within]
        · rw [List.getElem?_append_right (by omega), List.drop_drop, List.getElem?_drop, show at_ + bytes.length + (k - at_ - bytes.length) = k by omega, List.getElem?_map,
            List.getElem?_range inRoom, Option.map_some]
          simp [fill, show at_ ≤ k by omega, List.getElem?_eq_none (show bytes.length ≤ k - at_ by omega)]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  exact same ▸ whole

/-! ## The rules -/

namespace Goes

theorem sets {value : Table Gpr U64 → U64} (s : Sets i r value) (k : Goes X rest (σ.set r (value σ.regs))) : Goes X (i :: rest) σ :=
  fun here _ v m => m.compute here fun _ _ _ _ _ => s _ _ _ _ fun f => k here.tail f v (m.keep ..)

theorem address_low : (X.address rest).toNat < 2 ^ 47 := by
  have := X.small
  have : (X.address rest).toNat = base + X.file.length - (assemble rest).length := Nat.mod_eq_of_lt (by unfold roomStart at *; omega)
  unfold roomStart at *
  omega

theorem address_add (here : X.EndsWith (body ++ rest)) : X.address rest = X.address (body ++ rest) + codeSize body := by
  have inside := here.1.length_le
  rw [assemble_append, List.length_append] at inside
  rw [Setting.address, Setting.address, codeSize, Bits.ofNat, ← BitVec.ofNat_add, assemble_append, List.length_append]
  exact congrArg _ (by omega)

/-- Jumps to `target` after a comparison, if it says so. -/
theorem jumpsIf {cond : Insn.Cond} {offset : U64} {target : Code} {compares : Instr} {taken : Bool}
    (tests : ∀ (s : WpEnv) (a : IntRegs) x (Q : IntRegs → Contents → Prop), a.gpr = σ.regs → (∀ f, cond.holds f = taken → Q { a with flags := f } x.mem) → s.Computes compares a x Q)
    (there : X.EndsWith target) (jumps : X.address target = X.address rest + offset) (yes : taken = true → Goes X target σ) (no : taken = false → Goes X rest σ) :
    Goes X (compares :: jumpIf cond offset :: rest) σ := by
  refine fun here _ v m => m.compute here fun _ _ _ _ _ => tests _ _ _ _ rfl fun f is => m.compute here.tail fun _ _ _ _ _ => ?_
  exact .jcc (jumps ▸ address_low) (fun e => jumps ▸ yes (is ▸ e) there f v m) fun e => no (is ▸ e) here.tail.tail f v m

theorem jump {offset : U64} {target : Code} (there : X.EndsWith target) (jumps : X.address target = X.address rest + offset) (k : Goes X target σ) : Goes X (jumpBy offset :: rest) σ :=
  fun here f v m => m.compute here fun _ _ _ _ _ => .jumpBy (jumps ▸ address_low) (jumps ▸ k there f v m)

/-- Reads a byte of the file or of the room. -/
theorem load {from_ : Gpr} {start : U64} {b : Byte} (is : X.byteAt σ.room (σ.regs.get from_ + start).toNat = some b) (k : Goes X rest (σ.set r (b.zext 64))) :
    Goes X (loadByte r from_ start :: rest) σ := by
  intro here _ v m
  have low : (σ.regs.get from_ + start).toNat < 2 ^ 47 := by have := byteAt_low is; omega
  have one : PointsTo v.kernel.space X.footprint v.mem .read (σ.regs.get from_ + start).toNat [b] := m.reads fun i c found => by
    cases i with
    | zero => cases found; exact is
    | succ i => cases found
  exact m.compute here fun _ _ _ plain restarts => .loadByte plain restarts rfl one low (k here.tail _ v (m.keep ..))

/-- Writes a byte of the room. -/
theorem store {to : Gpr} {start : U64} {at_ : Nat} (is : (σ.regs.get to + start).toNat = roomStart + at_) (inside : at_ < X.room)
    (k : Goes X rest { σ with room := fill σ.room at_ [(σ.regs.get src).zext 8] }) : Goes X (storeByte to start src :: rest) σ := by
  intro here _ v m
  have := X.short
  have one := m.own (at_ := at_) (size := 1) inside
  refine m.compute here fun _ _ _ plain restarts => .storeByte plain restarts rfl rfl (is ▸ one) (by rw [is]; unfold roomStart at *; omega) ?_
  rw [is]
  exact k here.tail _ _ (m.stores (bytes := [_]) inside)

theorem exit {status : U64} (good : ∀ trace, Told X.input.isSome σ.read σ.written trace → X.good trace (.exited (status.slice 0 8))) : Goes X (Demo.exit status ++ rest) σ :=
  sets .movImm (sets .movImm fun here _ _ m => Step.halts fun _ _ _ _ => .exit (m.fetches here).choose_spec rfl (good _ m.told))

/-- After a system call only the result is known of RAX, and nothing of RCX and R11. -/
def Kept (g g' : Table Gpr U64) : Prop := ∀ q, [.rax, .rcx, .r11].contains q = false → g'.get q = g.get q

theorem kept_of {a b : IntRegs} {next result : U64} (back : Returns a next result b) : Kept a.gpr b.gpr := fun _ h => back.kept rfl h

/-- A write takes some of the bytes, and at least one. -/
theorem write {bytes : List Byte} (rax : σ.regs.get .rax = 1#64) (rdi : σ.regs.get .rdi = 1#64) (rdx : (σ.regs.get .rdx).toNat = bytes.length) (more : bytes ≠ [])
    (there : ∀ i b, bytes[i]? = some b → X.byteAt σ.room ((σ.regs.get .rsi).toNat + i) = some b)
    (taken : ∀ g n, 0 < n → n ≤ bytes.length → g.get .rax = .ofNat 64 n → Kept σ.regs g → Goes X rest { σ with regs := g, written := σ.written ++ bytes.take n }) :
    Goes X (syscall :: rest) σ := by
  have full : 0 < bytes.length := List.length_pos_iff.2 more
  have low : (σ.regs.get .rsi).toNat ≤ taskSize := by
    have := byteAt_low (there 0 bytes[0] (List.getElem?_eq_getElem full))
    unfold taskSize pageBytes
    omega
  refine fun here _ v m => Step.halts fun _ _ _ next => ?_
  have isOne : writes (.syscall .write [.value 1#64, .input bytes, .value (σ.regs.get .rdx)] false) = true := by
    simp [writes, transfers, isCallOn, writeCalls]; omega
  refine .write (fd := 1#64) (bytes := bytes) (m.fetches here).choose_spec ⟨rax, congrArg Param.int.truncate rdi, rfl, rfl, low⟩ rfl (m.reads there) rdx
    ⟨trivial, fun _ _ => ?_, fun _ _ _ => ⟨⟨1#64, [], none⟩, ⟨rfl, .inr full⟩, _, ⟨fun no => ?_, fun _ => ⟨rfl, rfl⟩⟩, rfl⟩, ?_⟩
  · have : ((X.input.isSome && reads (.syscall .write [.value 1#64, .input bytes, .value (σ.regs.get .rdx)] false)) || writes (.syscall .write [.value 1#64, .input bytes, .value (σ.regs.get .rdx)] false)) = true := by
      rw [isOne, Bool.or_true]
    exact ⟨this, .inr this⟩
  · simp [reads, transfers, isCallOn] at no
  intro reply sent ⟨_, _, _, allowed, _⟩
  have ⟨moved, quiet⟩ := allowed.2 isOne
  have notZero : reply.result ≠ 0#64 ∧ isErrno reply.result = false := by simpa [movedNothing] using moved
  have most : reply.result.toNat ≤ bytes.length := sent.most.resolve_left (by simp [notZero.2])
  have least : 0 < reply.result.toNat := by
    rcases Nat.eq_zero_or_pos reply.result.toNat with e | e
    · exact absurd (BitVec.eq_of_toNat_eq e) notZero.1
    · exact e
  have told : Told X.input.isSome σ.read (σ.written ++ bytes.take reply.result.toNat) (v.answered 0 (.syscall .write [.value 1#64, .input bytes, .value (σ.regs.get .rdx)] false) reply).trace := by
    have asks (e : Event interface) (is : isTransfer writeCalls 1#64 e = true) : talk X.input.isSome e = true := by rw [talk, is, Bool.or_true]
    refine ⟨(all_note ..).trans (Bool.and_eq_true_iff.2 ⟨(all_note ..).trans (Bool.and_eq_true_iff.2 ⟨m.told.only, asks _ isOne⟩), asks _ isOne⟩), ?_, ?_⟩
    · show readBy ((v.trace ++ [_]) ++ [_]) = _
      rw [readBy_add, readBy_add, m.told.read]; rfl
    · refine output_answered.trans (congr (congrArg _ m.told.written) ?_)
      rw [taken_write, notZero.2]; rfl
  refine ⟨trivial, fun _ raised => (nomatch quiet.symm.trans raised), fun _ ⟨g, _, _⟩ back => next _ _ ?_⟩
  cases back.rip
  exact taken g reply.result.toNat least most (back.rax.trans (BitVec.eq_of_toNat_eq (by simp))) (kept_of back) here.tail _ _
    { m with told := told, input := fun h => ⟨(m.input h).open_, (m.input h).passes, (m.input h).kept⟩ }

/-- A read gives the next bytes of the input, as many as Linux likes, and none only when none are left. Behind them the buffer can have anything. -/
theorem read {input : List Byte} {at_ : Nat} (is : X.input = some input) (rax : σ.regs.get .rax = 0#64) (rdi : σ.regs.get .rdi = 0#64) (rsi : (σ.regs.get .rsi).toNat = roomStart + at_)
    (more : 0 < (σ.regs.get .rdx).toNat) (inside : at_ + (σ.regs.get .rdx).toNat ≤ X.room)
    (taken : ∀ g n bytes, bytes.length ≤ (σ.regs.get .rdx).toNat → n ≤ bytes.length → bytes.take n = (input.drop σ.read).take n → n ≤ (input.drop σ.read).length → (n = 0 → input.drop σ.read = []) →
      g.get .rax = .ofNat 64 n → Kept σ.regs g → Goes X rest { σ with regs := g, read := σ.read + n, room := fill σ.room at_ bytes }) :
    Goes X (syscall :: rest) σ := by
  refine fun here _ v m => Step.halts fun _ _ _ next => .call (m.fetches here).choose_spec fun u rcx r11 plain idle entry => ?_
  have gpr : u.gpr = (σ.regs.set .rcx rcx).set .r11 r11 := congrArg IntRegs.gpr entry
  have may := m.input (by rw [is]; rfl)
  have short := X.short
  have own := m.own (at_ := at_) (size := (σ.regs.get .rdx).toNat) inside
  rw [← rsi] at own
  have isRead : reads (readRequest 0#64 (σ.regs.get .rsi) (σ.regs.get .rdx)) = true := by
    show transfers [.read] 0#64 (.syscall .read [.value 0#64, .output (σ.regs.get .rdx).toNat, .value (σ.regs.get .rdx)] false) = true
    simp [transfers, isCallOn]; omega
  have noWrite : writes (readRequest 0#64 (σ.regs.get .rsi) (σ.regs.get .rdx)) = false := rfl
  have t : Transfer u.gpr 0#64 0#64 (σ.regs.get .rsi) (σ.regs.get .rdx) := by
    rw [gpr]
    exact Transfer.entered ⟨rax, congrArg Param.int.truncate rdi, rfl, rfl, by unfold taskSize pageBytes; omega⟩ rcx r11
  refine read_wp t idle may.passes may.open_ own (by simp) (may.kept _ _ (by omega) (by omega)) ⟨trivial, fun _ _ => ?_, fun left _ _ => ?_, ?_⟩
  · have : ((X.input.isSome && reads (readRequest 0#64 (σ.regs.get .rsi) (σ.regs.get .rdx))) || writes (readRequest 0#64 (σ.regs.get .rsi) (σ.regs.get .rdx))) = true := by
      rw [is, isRead]; rfl
    exact ⟨this, .inr this⟩
  · -- one byte, or none at the end
    cases left with
    | nil => exact ⟨⟨0#64, [[]], none⟩, ⟨[], rfl, by simp, .inr (by simp)⟩, _, ⟨fun _ => ⟨rfl, rfl, rfl, by simp, fun _ => rfl⟩, fun yes => nomatch noWrite.symm.trans yes⟩, rfl⟩
    | cons b left => exact ⟨⟨1#64, [[b]], none⟩, ⟨[b], rfl, more, .inr (by simp)⟩, _, ⟨fun _ => ⟨rfl, rfl, by simp, by simp, fun none => by simp at none⟩, fun yes => nomatch noWrite.symm.trans yes⟩, rfl⟩
  intro reply got ⟨left, _, reached, fair, _⟩
  have gives := fair.1 isRead
  have leftIs : left = input.drop σ.read := by
    have := left_of_trace reached
    rw [is] at this
    have asked : readBy (v.asked 0 (readRequest 0#64 (σ.regs.get .rsi) (σ.regs.get .rdx))).trace = σ.read := by
      show readBy (v.trace ++ [_]) = _
      rw [readBy_add, m.told.read]; rfl
    rwa [asked] at this
  subst leftIs
  refine ⟨trivial, fun bytes got => ?_⟩
  have result : reply.result.toNat ≤ bytes.length := got.result.resolve_left (by simp [gives.fine])
  have bytesAre : reply.outputs.headD [] = bytes := by rw [got.outputs]; rfl
  have told : Told X.input.isSome (σ.read + reply.result.toNat) σ.written (v.answered 0 (readRequest 0#64 (σ.regs.get .rsi) (σ.regs.get .rdx)) reply).trace := by
    have asks (e : Event interface) (yes : isTransfer [.read] 0#64 e = true) : talk X.input.isSome e = true := by rw [talk, yes, is]; rfl
    refine ⟨(all_note ..).trans (Bool.and_eq_true_iff.2 ⟨(all_note ..).trans (Bool.and_eq_true_iff.2 ⟨m.told.only, asks _ isRead⟩), asks _ isRead⟩), ?_, ?_⟩
    · show readBy ((v.trace ++ [_]) ++ [_]) = _
      rw [readBy_add, readBy_add, m.told.read]
      show σ.read + 0 + given (.reply 0 (.syscall .read [.value 0#64, .output (σ.regs.get .rdx).toNat, .value (σ.regs.get .rdx)] false) reply) = _
      simp [given, gives.fine]
    · exact output_answered.trans ((congrArg (· ++ _) m.told.written).trans (List.append_nil _))
  refine Program.back plain idle entry fun ⟨g, _, _⟩ back => next _ _ ?_
  cases back.rip
  refine taken g reply.result.toNat bytes got.fits result (bytesAre ▸ gives.next) gives.most (fun none => gives.least (BitVec.eq_of_toNat_eq none)) (back.rax.trans (BitVec.eq_of_toNat_eq (by simp)))
    (kept_of back) here.tail _ _ ?_
  have stored := m.stores (at_ := at_) (bytes := bytes) (by have := got.fits; omega)
  rw [← rsi] at stored
  exact { stored with told := told, input := fun h => ⟨(m.input h).open_, (m.input h).passes, (m.input h).kept⟩ }

end Goes

end Executable
