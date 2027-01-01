import Executable.File

/-!
# Programs that are used again and again

Blocks that read all of the input, go through some bytes, put bytes behind the output, and write the output, each with what it does. They share one way of using registers (`Work`):
R12 is how many bytes the input has, R14 is the address behind the last byte of the output, and R15 is 1. The input is at the beginning of the room, and the output at `most`.
-/

namespace Executable

open X86 X86.User X86.User.Linux X86.User.WpEnv X86.Demo Gpr

/-- A byte of a file, in the words of the model. -/
def toByte (b : UInt8) : Byte := b.toBitVec

theorem toNat_ofNat {n : Nat} (h : n < 2 ^ 64) : (Bits.ofNat 64 n).toNat = n := Nat.mod_eq_of_lt h

theorem add_ofNat {n m : Nat} : Bits.ofNat 64 n + Bits.ofNat 64 m = Bits.ofNat 64 (n + m) := (BitVec.ofNat_add n m).symm

theorem sub_ofNat {n m : Nat} (h : m ≤ n) (small : n < 2 ^ 64) : Bits.ofNat 64 n - Bits.ofNat 64 m = Bits.ofNat 64 (n - m) := by
  refine BitVec.eq_of_toNat_eq ?_
  rw [Bits.ofNat, Bits.ofNat, Bits.ofNat, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem ofNat_inj {n m : Nat} (hn : n < 2 ^ 64) (hm : m < 2 ^ 64) : Bits.ofNat 64 n = Bits.ofNat 64 m ↔ n = m :=
  ⟨fun e => by rw [← toNat_ofNat hn, ← toNat_ofNat hm, e], congrArg _⟩

/-! ## Bytes in the room -/

/-- These bytes are in the room from a place on. -/
def Has (room : Nat → Byte) (at_ : Nat) (bytes : List Byte) : Prop := ∀ i b, bytes[i]? = some b → room (at_ + i) = b

theorem Has.append {room : Nat → Byte} {at_ : Nat} {xs ys : List Byte} (h : Has room at_ xs) (k : Has room (at_ + xs.length) ys) : Has room at_ (xs ++ ys) := by
  intro i b hb
  by_cases inside : i < xs.length
  · exact h i b (by rwa [List.getElem?_append_left inside] at hb)
  · rw [List.getElem?_append_right (by omega)] at hb
    have := k _ b hb
    rwa [show at_ + xs.length + (i - xs.length) = at_ + i by omega] at this

theorem has_fill {room : Nat → Byte} {at_ : Nat} {bytes : List Byte} : Has (fill room at_ bytes) at_ bytes := by
  intro i b hb
  simp [fill, hb]

theorem Has.fill_outside {room : Nat → Byte} {at_ at' : Nat} {xs bytes : List Byte} (h : Has room at_ xs) (out : at_ + xs.length ≤ at' ∨ at' + bytes.length ≤ at_) : Has (fill room at' bytes) at_ xs := by
  intro i b hb
  have ⟨inside, _⟩ := List.getElem?_eq_some_iff.1 hb
  rw [← h i b hb]
  unfold fill
  split
  · rw [List.getElem?_eq_none (by omega)]; rfl
  · rfl

theorem Has.take {room : Nat → Byte} {at_ : Nat} {xs : List Byte} (h : Has room at_ xs) (n : Nat) : Has room at_ (xs.take n) := by
  intro i b hb
  refine h i b ?_
  have ⟨inside, _⟩ := List.getElem?_eq_some_iff.1 hb
  rw [List.length_take] at inside
  rwa [List.getElem?_take_of_lt (by omega)] at hb

theorem fill_nothing {room : Nat → Byte} {at_ : Nat} : fill room at_ [] = room := by
  funext i; simp [fill]

/-- One byte, and then the others. -/
theorem fill_cons {room : Nat → Byte} {at_ : Nat} {b : Byte} {bytes : List Byte} : fill (fill room at_ [b]) (at_ + 1) bytes = fill room at_ (b :: bytes) := by
  funext i
  unfold fill
  rcases Nat.lt_trichotomy i at_ with h | rfl | h
  · simp [show ¬ at_ ≤ i by omega, show ¬ at_ + 1 ≤ i by omega]
  · simp [show ¬ i + 1 ≤ i by omega]
  · have : i - at_ = (i - (at_ + 1)) + 1 := by omega
    simp [show at_ ≤ i by omega, show at_ + 1 ≤ i by omega, this]

variable {X : Setting}

theorem byteAt_room {room : Nat → Byte} {i : Nat} (inside : i < X.room) : X.byteAt room (roomStart + i) = some (room i) := by
  have := X.small
  rw [Setting.byteAt, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

/-! ## All of the input -/

/-- Reads standard input to its end, into the first bytes of the room, but no more than `most`. R12 is how many bytes there are then. -/
def readAll (most : Nat) : Block :=
  .put r12 0 ++ .put r13 1 ++
  .loop (.is r13 1) (
    .put rsi (.ofNat 64 roomStart) ++ .alu .add rsi r12 ++ .put rdx (.ofNat 64 most) ++ .alu .sub rdx r12 ++
    .cond (.is rdx 0) (.put r13 0) (
      .read ++ .cond (.less rdx rax) (.exit 1) .skip ++ .alu .add r12 rax ++ .cond (.is rax 0) (.put r13 0) .skip))

/-- spec 080 FR6: all of the input is there then, or its first `most` bytes. -/
theorem readAll_wp {input : List Byte} {most : Nat} {σ : Now} {Q : Now → Prop} (is : X.input = some input) (fresh : σ.read = 0) (inside : most ≤ X.room)
    (then_ : ∀ τ : Now, τ.read = min input.length most → τ.written = σ.written → τ.regs.get r12 = .ofNat 64 (min input.length most) → Has τ.room 0 (input.take most) → Q τ) : (readAll most).wp X Q σ := by
  have small := X.short
  refine ⟨fun n τ => ∃ k, k ≤ input.length ∧ k ≤ most ∧ τ.read = k ∧ τ.written = σ.written ∧ τ.regs.get r12 = .ofNat 64 k ∧ Has τ.room 0 (input.take k) ∧
    ((τ.regs.get r13 = 1 ∧ n = input.length - k + 1) ∨ (τ.regs.get r13 = 0 ∧ n = 0 ∧ k = min input.length most)),
    ⟨input.length + 1, 0, Nat.zero_le _, Nat.zero_le _, fresh, rfl, rfl, by intro i b hb; simp at hb, .inl ⟨rfl, rfl⟩⟩, ?_⟩
  rintro n τ ⟨k, left, fits, read, wrote, r12_, has, state⟩
  rcases state with ⟨going, n_⟩ | ⟨done, rfl, e⟩
  · rw [ite_eq_left (by simp [Test.holds, going])]
    have begin_ : roomStart = 1073741824 := rfl
    have rsi_ : Bits.ofNat 64 roomStart + τ.regs.get r12 = .ofNat 64 (roomStart + k) := by rw [r12_, add_ofNat]
    have rdx_ : Bits.ofNat 64 most - τ.regs.get r12 = .ofNat 64 (most - k) := by rw [r12_, sub_ofNat fits (by omega)]
    have rdx_n : (Bits.ofNat 64 most - τ.regs.get r12).toNat = most - k := by rw [rdx_, toNat_ofNat (by omega)]
    show Block.wp X (.cond _ _ _) _ _
    unfold Block.wp
    split
    · next full =>
      have full : Bits.ofNat 64 most - τ.regs.get r12 = 0#64 := of_decide_eq_true full
      rw [full] at rdx_n
      have : k = most := by have : Bits.toNat (0#64 : U64) = 0 := rfl; omega
      exact ⟨0, by omega, k, left, fits, read, wrote, r12_, has, .inr ⟨rfl, rfl, by omega⟩⟩
    · next some_ =>
      have some_ : ¬ Bits.ofNat 64 most - τ.regs.get r12 = 0#64 := fun e => some_ (decide_eq_true e)
      refine ⟨input, k, is, ?_, ?_, ?_, fun g m bytes short_ part same few last rax_ kept => ?_⟩
      · show (Bits.ofNat 64 roomStart + τ.regs.get r12).toNat = _
        rw [rsi_, toNat_ofNat (by omega)]
      · exact Nat.pos_of_ne_zero fun e => some_ (BitVec.eq_of_toNat_eq e)
      · show k + (Bits.ofNat 64 most - τ.regs.get r12).toNat ≤ _
        rw [rdx_n]; omega
      replace short_ : bytes.length ≤ most - k := rdx_n ▸ short_
      replace same : bytes.take m = (input.drop k).take m := read ▸ same
      replace few : m ≤ input.length - k := by have : m ≤ (input.drop τ.read).length := few; rwa [read, List.length_drop] at this
      replace last : m = 0 → input.length ≤ k := fun e => by have : input.drop τ.read = [] := last e; rwa [read, List.drop_eq_nil_iff] at this
      have rdx' : g.get rdx = Bits.ofNat 64 most - τ.regs.get r12 := kept rdx rfl
      have r12' : g.get r12 = .ofNat 64 k := (kept r12 rfl).trans r12_
      have r13' : g.get r13 = 1 := (kept r13 rfl).trans going
      have rax_n : (g.get rax).toNat = m := by rw [rax_, toNat_ofNat (by omega)]
      have r12'' : g.get r12 + g.get rax = .ofNat 64 (k + m) := by rw [r12', rax_, add_ofNat]
      have has' : Has (fill τ.room k bytes) 0 (input.take (k + m)) := by
        rw [List.take_add, ← same]
        refine (has.fill_outside (.inl (by simp; omega))).append ?_
        rw [List.length_take_of_le left, Nat.zero_add]
        exact has_fill.take m
      show Block.wp X (.cond _ _ _) _ _
      unfold Block.wp
      rw [ite_eq_right (by simp only [Test.holds, decide_eq_true_eq]; rw [rdx', rdx_n, rax_n]; omega)]
      show Block.wp X (.cond _ _ _) _ _
      unfold Block.wp
      split
      · next none =>
        have none : g.get rax = 0#64 := of_decide_eq_true none
        rw [none] at rax_n
        have none : m = 0 := rax_n.symm
        have := last none
        exact ⟨0, by omega, k + m, by omega, by omega, congrArg (· + m) read, wrote, r12'', has', .inr ⟨rfl, rfl, by omega⟩⟩
      · next more =>
        have more : m ≠ 0 := fun e => more (decide_eq_true (rax_.trans (e ▸ rfl)))
        exact ⟨input.length - (k + m) + 1, by omega, k + m, by omega, by omega, congrArg (· + m) read, wrote, r12'', has', .inl ⟨r13', rfl⟩⟩
  · rw [ite_eq_right (by simp [Test.holds, done])]
    refine then_ τ (read.trans e) wrote (by rw [r12_, e]) ?_
    rw [e] at has
    rwa [show input.take most = input.take (min input.length most) by rw [List.take_eq_take_iff]; omega]

/-! ## The output -/

/-- What is fixed for the blocks that make the output: the input is at the beginning of the room, and the output begins at `start`. -/
structure Work (X : Setting) (start : Nat) (input : List Byte) (out : List Byte) (σ : Now) : Prop where
  r12 : σ.regs.get r12 = .ofNat 64 input.length
  r14 : σ.regs.get r14 = .ofNat 64 (roomStart + start + out.length)
  r15 : σ.regs.get r15 = 1#64
  before : input.length ≤ start
  input : Has σ.room 0 input
  out : Has σ.room start out

/-- Puts one byte behind the output. -/
def add (b : Byte) : Block := .put rax (b.zext 64) ++ .store r14 0 rax ++ .alu .add r14 r15

/-- What is the same before and after: all registers but RAX and R14, what has been read and what has been written. -/
structure Same (σ τ : Now) : Prop where
  regs : ∀ q, [rax, Gpr.r14].contains q = false → τ.regs.get q = σ.regs.get q
  read : τ.read = σ.read
  written : τ.written = σ.written

theorem Same.refl {σ : Now} : Same σ σ := ⟨fun _ _ => rfl, rfl, rfl⟩

theorem Same.trans {σ τ υ : Now} (h : Same σ τ) (k : Same τ υ) : Same σ υ := ⟨fun q hq => (k.regs q hq).trans (h.regs q hq), k.read.trans h.read, k.written.trans h.written⟩

variable {start : Nat} {input out : List Byte} {σ : Now} {Q : Now → Prop}

/-- R14 goes one further, whatever register the byte comes from. -/
theorem Work.more {b : Byte} {src : Gpr} (w : Work X start input out σ) (room : start + out.length + 1 ≤ X.room) (is : (σ.regs.get src).zext 8 = b) (then_ : ∀ τ, Work X start input (out ++ [b]) τ → Same σ τ → Q τ) :
    Block.wp X (.store Gpr.r14 0 src ++ .alu .add Gpr.r14 Gpr.r15) Q σ := by
  have short := X.short
  have address : (σ.regs.get Gpr.r14 + 0).toNat = roomStart + (start + out.length) := by
    rw [w.r14, show (0 : U64) = .ofNat 64 0 from rfl, add_ofNat, toNat_ofNat (by omega)]; omega
  refine ⟨start + out.length, address, by omega, then_ _ ⟨w.r12, ?_, w.r15, w.before, ?_, ?_⟩ ⟨fun q hq => ?_, rfl, rfl⟩⟩
  · show σ.regs.get Gpr.r14 + σ.regs.get Gpr.r15 = _
    rw [w.r14, w.r15, show (1#64 : U64) = .ofNat 64 1 from rfl, add_ofNat, List.length_append]; rfl
  · exact w.input.fill_outside (.inl (by have := w.before; omega))
  · rw [is]; exact (w.out.fill_outside (.inl (by omega))).append has_fill
  · have : q ≠ Gpr.r14 := by rintro rfl; cases hq
    show (σ.regs.set Gpr.r14 _).get q = _
    rw [Table.get_set]; simp [this]

theorem add_wp {b : Byte} (w : Work X start input out σ) (room : start + out.length + 1 ≤ X.room) (then_ : ∀ τ, Work X start input (out ++ [b]) τ → Same σ τ → Q τ) : (add b).wp X Q σ := by
  have w' : Work X start input out (σ.set rax (b.zext 64)) := ⟨w.r12, w.r14, w.r15, w.before, w.input, w.out⟩
  have byte : (b.zext 64).zext 8 = b := by simp [Bits.zext]
  refine w'.more (src := rax) room byte fun τ h same => then_ τ h ⟨fun q hq => (same.regs q hq).trans ?_, same.read, same.written⟩
  have : q ≠ rax := by rintro rfl; cases hq
  show (σ.regs.set rax _).get q = _
  rw [Table.get_set]; simp [this]

/-- Puts some bytes behind the output. -/
def addAll : List Byte → Block
  | [] => .skip
  | b :: bytes => add b ++ addAll bytes

theorem addAll_wp : ∀ {bytes : List Byte} {out : List Byte} {σ : Now} {Q : Now → Prop}, Work X start input out σ → start + out.length + bytes.length ≤ X.room →
    (∀ τ, Work X start input (out ++ bytes) τ → Same σ τ → Q τ) → (addAll bytes).wp X Q σ
  | [], out, σ, Q, w, _, then_ => then_ σ (by rwa [List.append_nil]) .refl
  | b :: bytes, out, σ, Q, w, room, then_ => by
    rw [List.length_cons] at room
    refine add_wp w (by omega) fun τ h same => addAll_wp h (by rw [List.length_append]; simp; omega) fun υ k same' => then_ υ (by rwa [List.append_assoc] at k) (same.trans same')

/-! ## For each byte -/

/-- What is put for a byte: the texts for some of them, and the byte itself for all others. -/
def translate (table : List (Byte × List Byte)) (b : Byte) : List Byte := (table.lookup b).getD [b]

/-- The byte is in RBX. -/
def putFor : List (Byte × List Byte) → Block
  | [] => .store Gpr.r14 0 rbx ++ .alu .add Gpr.r14 Gpr.r15
  | (b, bytes) :: table => .cond (.is rbx (b.zext 64)) (addAll bytes) (putFor table)

theorem zext_inj {a b : Byte} (h : a.zext 64 = b.zext 64) : a = b := by
  have := congrArg (·.zext 8) h
  simpa [Bits.zext] using this

theorem putFor_wp {b : Byte} {most : Nat} : ∀ {table : List (Byte × List Byte)} {σ : Now} {Q : Now → Prop}, Work X start input out σ → σ.regs.get rbx = b.zext 64 → (translate table b).length ≤ most →
    start + out.length + most ≤ X.room → (∀ τ, Work X start input (out ++ translate table b) τ → Same σ τ → Q τ) → (putFor table).wp X Q σ
  | [], σ, Q, w, rbx_, short, room, then_ => w.more (src := rbx) (b := b) (by have : (translate [] b).length = 1 := rfl; omega) (by rw [rbx_]; simp [Bits.zext]) then_
  | (c, bytes) :: table, σ, Q, w, rbx_, short, room, then_ => by
    show Block.wp X (.cond _ _ _) _ _
    unfold Block.wp
    split
    · next same =>
      have same : σ.regs.get rbx = c.zext 64 := of_decide_eq_true same
      obtain rfl : b = c := zext_inj (rbx_.symm.trans same)
      have is : translate ((b, bytes) :: table) b = bytes := by simp [translate]
      rw [is] at short then_
      exact addAll_wp w (by omega) then_
    · next other =>
      have other : b ≠ c := fun e => other (decide_eq_true (rbx_.trans (e ▸ rfl)))
      have is : translate ((c, bytes) :: table) b = translate table b := by simp [translate, List.lookup_cons, beq_eq_false_iff_ne.2 other]
      rw [is] at short then_
      exact putFor_wp w rbx_ short room then_

/-- Goes through all bytes of the input. RSI is the address of the byte, RBP how many are done, and RBX the byte itself. -/
def forEach (table : List (Byte × List Byte)) : Block :=
  .put rsi (.ofNat 64 roomStart) ++ .put rbp 0 ++ .loop (.less rbp r12) (.load rbx rsi 0 ++ putFor table ++ .alu .add rsi Gpr.r15 ++ .alu .add rbp Gpr.r15)

theorem flatMap_short {table : List (Byte × List Byte)} {most : Nat} (each : ∀ b, (translate table b).length ≤ most) : ∀ xs : List Byte, (xs.flatMap (translate table)).length ≤ xs.length * most
  | [] => by simp
  | x :: xs => by
    have := flatMap_short each xs
    have := each x
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul]
    omega

/-- spec 080 FR6: for each byte of the input, what the table says. -/
theorem forEach_wp {table : List (Byte × List Byte)} {most : Nat} (each : ∀ b, (translate table b).length ≤ most) (w : Work X start input out σ) (room : start + out.length + input.length * most ≤ X.room)
    (then_ : ∀ τ, Work X start input (out ++ input.flatMap (translate table)) τ → τ.read = σ.read → τ.written = σ.written → Q τ) : (forEach table).wp X Q σ := by
  have begin_ : roomStart = 1073741824 := rfl
  have high := X.short
  have before := w.before
  refine ⟨fun n τ => ∃ k, k ≤ input.length ∧ n = input.length - k ∧ τ.regs.get rsi = .ofNat 64 (roomStart + k) ∧ τ.regs.get rbp = .ofNat 64 k ∧ Work X start input (out ++ (input.take k).flatMap (translate table)) τ ∧
    τ.read = σ.read ∧ τ.written = σ.written, ⟨input.length, 0, Nat.zero_le _, rfl, rfl, rfl, ?_, rfl, rfl⟩, ?_⟩
  · rw [List.take_zero, List.flatMap_nil, List.append_nil]
    exact ⟨w.r12, w.r14, w.r15, w.before, w.input, w.out⟩
  rintro n τ ⟨k, left, rfl, rsi_, rbp_, work, read, written⟩
  have rbp_n : (τ.regs.get rbp).toNat = k := by rw [rbp_, toNat_ofNat (by omega)]
  have r12_n : (τ.regs.get r12).toNat = input.length := by rw [work.r12, toNat_ofNat (by omega)]
  split
  · next going =>
    have going : k < input.length := by
      have := of_decide_eq_true going
      rwa [rbp_n, r12_n] at this
    have here := List.getElem?_eq_getElem going
    have byte : τ.room k = input[k] := by have := work.input k _ here; rwa [Nat.zero_add] at this
    have address : (τ.regs.get rsi + 0).toNat = roomStart + k := by rw [rsi_, show (0 : U64) = .ofNat 64 0 from rfl, add_ofNat, toNat_ofNat (by omega)]; omega
    have short := flatMap_short each (input.take k)
    rw [List.length_take_of_le left] at short
    have all : (k + 1) * most ≤ input.length * most := Nat.mul_le_mul_right _ going
    rw [Nat.add_mul] at all
    refine ⟨input[k], by rw [address, byteAt_room (by omega), byte], ?_⟩
    have work' : Work X start input (out ++ (input.take k).flatMap (translate table)) (τ.set rbx (input[k].zext 64)) := ⟨work.r12, work.r14, work.r15, work.before, work.input, work.out⟩
    refine putFor_wp (most := most) work' rfl (each _) (by rw [List.length_append]; omega) fun υ h same => ?_
    have rsi' : υ.regs.get rsi = .ofNat 64 (roomStart + k) := (same.regs rsi rfl).trans rsi_
    have rbp' : υ.regs.get rbp = .ofNat 64 k := (same.regs rbp rfl).trans rbp_
    refine ⟨input.length - (k + 1), by omega, k + 1, going, rfl, ?_, ?_, ?_, same.read.trans read, same.written.trans written⟩
    · show υ.regs.get rsi + υ.regs.get Gpr.r15 = _
      rw [rsi', h.r15, show (1#64 : U64) = .ofNat 64 1 from rfl, add_ofNat]; rfl
    · show υ.regs.get rbp + υ.regs.get Gpr.r15 = _
      rw [rbp', h.r15, show (1#64 : U64) = .ofNat 64 1 from rfl, add_ofNat]
    · have next : out ++ (input.take (k + 1)).flatMap (translate table) = out ++ (input.take k).flatMap (translate table) ++ translate table input[k] := by
        rw [List.take_add_one, here, Option.toList_some, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
      rw [next]
      exact ⟨h.r12, h.r14, h.r15, h.before, h.input, h.out⟩
  · next done =>
    have : k = input.length := by
      have : ¬ (τ.regs.get rbp).toNat < (τ.regs.get r12).toNat := fun h => done (decide_eq_true h)
      omega
    subst this
    rw [List.take_length] at work
    exact then_ τ work read written

/-! ## Writing the output -/

/-- Writes the bytes from RBX to R14, and ends the process. RBX is always the address of the first byte that isn't written yet. -/
def send : Block :=
  .loop (.less rbx Gpr.r14) (.copy rsi rbx ++ .copy rdx Gpr.r14 ++ .alu .sub rdx rbx ++ .write ++ .cond (.less rdx rax) (.exit 1) .skip ++ .alu .add rbx rax) ++ .exit 0

/-- spec 080 FR6: everything is written then, in pieces of any size, and the process ends with 0. The bytes can be in the file or in the room. -/
theorem send_wp {start : Nat} {out : List Byte} (rbx_ : σ.regs.get rbx = .ofNat 64 start) (r14_ : σ.regs.get Gpr.r14 = .ofNat 64 (start + out.length)) (low : start + out.length ≤ 2 ^ 46)
    (there : ∀ i b, out[i]? = some b → X.byteAt σ.room (start + i) = some b) (fresh : σ.written = []) (good : ∀ trace, Told X.input.isSome σ.read out trace → X.good trace (.exited 0#8)) :
    send.wp X Q σ := by
  refine ⟨fun n τ => ∃ k, k ≤ out.length ∧ n = out.length - k ∧ τ.regs.get rbx = .ofNat 64 (start + k) ∧ τ.regs.get Gpr.r14 = .ofNat 64 (start + out.length) ∧ τ.room = σ.room ∧
    τ.read = σ.read ∧ τ.written = out.take k, ⟨out.length, 0, Nat.zero_le _, rfl, rbx_, r14_, rfl, rfl, fresh⟩, ?_⟩
  rintro n τ ⟨k, left, rfl, rbx_, r14_, room, read, written⟩
  have rbx_n : (τ.regs.get rbx).toNat = start + k := by rw [rbx_, toNat_ofNat (by omega)]
  have r14_n : (τ.regs.get Gpr.r14).toNat = start + out.length := by rw [r14_, toNat_ofNat (by omega)]
  split
  · next going =>
    have going : k < out.length := by
      have := of_decide_eq_true going
      rw [rbx_n, r14_n] at this; omega
    have rdx_ : τ.regs.get Gpr.r14 - τ.regs.get rbx = .ofNat 64 (out.length - k) := by
      rw [rbx_, r14_, sub_ofNat (by omega) (by omega)]; congr 1; omega
    have rdx_n : (τ.regs.get Gpr.r14 - τ.regs.get rbx).toNat = out.length - k := by rw [rdx_, toNat_ofNat (by omega)]
    refine ⟨out.drop k, ?_, ?_, ?_, fun g m least most rax_ kept => ?_⟩
    · rw [List.length_drop]; exact rdx_n
    · exact fun e => by have := List.drop_eq_nil_iff.1 e; omega
    · intro i b hb
      rw [List.getElem?_drop] at hb
      show X.byteAt τ.room ((τ.regs.get rbx).toNat + i) = _
      rw [rbx_n, room, Nat.add_assoc]
      exact there _ b hb
    rw [List.length_drop] at most
    have rdx' : g.get rdx = τ.regs.get Gpr.r14 - τ.regs.get rbx := kept rdx rfl
    have rbx' : g.get rbx = .ofNat 64 (start + k) := (kept rbx rfl).trans rbx_
    have r14' : g.get Gpr.r14 = .ofNat 64 (start + out.length) := (kept Gpr.r14 rfl).trans r14_
    have rax_n : (g.get rax).toNat = m := by rw [rax_, toNat_ofNat (by omega)]
    show Block.wp X (.cond _ _ _) _ _
    unfold Block.wp
    rw [ite_eq_right (by simp only [Test.holds, decide_eq_true_eq]; rw [rdx', rdx_n, rax_n]; omega)]
    refine ⟨out.length - (k + m), by omega, k + m, by omega, rfl, ?_, r14', room, read, ?_⟩
    · show g.get rbx + g.get rax = _
      rw [rbx', rax_, add_ofNat, Nat.add_assoc]
    · show τ.written ++ (out.drop k).take m = _
      rw [written, List.take_add]
  · next done =>
    have : k = out.length := by
      have : ¬ (τ.regs.get rbx).toNat < (τ.regs.get Gpr.r14).toNat := fun h => done (decide_eq_true h)
      omega
    subst this
    rw [List.take_length] at written
    exact fun trace told => good trace (by rw [← read, ← written]; exact told)

/-- Writes the output, and ends the process. -/
def sendOutput (start : Nat) : Block := .put rbx (.ofNat 64 (roomStart + start)) ++ send

theorem sendOutput_wp (w : Work X start input out σ) (room : start + out.length ≤ X.room) (fresh : σ.written = []) (good : ∀ trace, Told X.input.isSome σ.read out trace → X.good trace (.exited 0#8)) :
    (sendOutput start).wp X Q σ := by
  have high := X.short
  refine send_wp (σ := σ.set rbx _) (start := roomStart + start) rfl w.r14 (by omega) (fun i b hb => ?_) fresh good
  have ⟨inside, _⟩ := List.getElem?_eq_some_iff.1 hb
  show X.byteAt σ.room _ = _
  rw [Nat.add_assoc, byteAt_room (by omega), w.out i b hb]

end Executable
