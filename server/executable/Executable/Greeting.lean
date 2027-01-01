import Executable.Steps

/-!
# A page around a text that comes from outside

`around before behind` is an executable that reads a text from standard input and writes `before`, then that text as React escapes it, and then `behind`. `around_correct` is the theorem: for every
input. An input of `most` bytes or more gets no page, and ends with 1.
-/

namespace Executable

open X86 X86.User X86.User.Linux X86.User.WpEnv X86.Demo Gpr

/-- What React writes for the characters that mean something in HTML (`escapeTextForBrowser` in React DOM). -/
def escapes : List (Byte × List Byte) := [(34, ascii "&quot;"), (38, ascii "&amp;"), (39, ascii "&#x27;"), (60, ascii "&lt;"), (62, ascii "&gt;")]

/-- The bytes of a text with those in their places. -/
def escaped (text : List Byte) : List Byte := text.flatMap (translate escapes)

/-- The same for the characters of a text. -/
def escapeText (text : List Char) : List Char := text.flatMap fun
  | '"' => "&quot;".toList
  | '&' => "&amp;".toList
  | '\'' => "&#x27;".toList
  | '<' => "&lt;".toList
  | '>' => "&gt;".toList
  | c => [c]

/-- A text in UTF-8. -/
def inUtf8 (text : List Char) : List Byte := (text.flatMap String.utf8EncodeChar).map toByte

/-- How many bytes an input can have: 1 MB. -/
def most : Nat := 1048576

def aroundBlock (before behind : List Byte) : Block :=
  readAll most ++ .cond (.below r12 (.ofNat 64 most)) .skip (.exit 1) ++ .put Gpr.r14 (.ofNat 64 (roomStart + most)) ++ .put Gpr.r15 1 ++
    addAll before ++ forEach escapes ++ addAll behind ++ sendOutput most

def around (before behind : List Byte) : Program where
  text := []
  pages := 2048
  block := aroundBlock before behind

/-- The process has read all of its input, has written `text` to standard output, has done nothing else, and has ended with 0. -/
def Answers (input text : List Byte) (trace : List (Event interface)) (status : ExitStatus) : Prop := Told true input.length text trace ∧ status = .exited 0#8

theorem translate_short {most : Nat} (one : 1 ≤ most) : ∀ {table : List (Byte × List Byte)}, (∀ y ∈ table, y.2.length ≤ most) → ∀ b, (translate table b).length ≤ most
  | [], _, _ => one
  | (c, bytes) :: table, all, b => by
    have rest := translate_short one (table := table) (fun y hy => all y (List.mem_cons_of_mem _ hy)) b
    by_cases e : b = c
    · subst e; simpa [translate] using all _ (.head _)
    · have : translate ((c, bytes) :: table) b = translate table b := by simp [translate, List.lookup_cons, beq_eq_false_iff_ne.2 e]
      rw [this]; exact rest

theorem escaped_short : ∀ b : Byte, (translate escapes b).length ≤ 6 := translate_short (by decide) (by decide)

theorem around_room {before behind : List Byte} : (around before behind).room = 8388608 := by
  show 2048 * 4096 = 8388608
  decide +kernel

/-- spec 080 FR6: for every input. -/
theorem around_correct {before behind : List Byte} (right : (around before behind).right = true) (short : before.length + behind.length ≤ 2 ^ 20) {input : List Byte} (fits : input.length < most) :
    EndsWell (some input) (around before behind).file (Answers input (before ++ escaped input ++ behind)) := by
  refine Program.correct right fun X σ b => ?_
  have room : X.room = 8388608 := b.room.trans around_room
  have small : most = 1048576 := rfl
  show Block.wp X (aroundBlock before behind) _ σ
  unfold aroundBlock
  refine readAll_wp b.input_ b.read (by omega) fun τ read written r12_ has => ?_
  rw [Nat.min_eq_left (Nat.le_of_lt fits)] at read r12_
  rw [List.take_of_length_le (Nat.le_of_lt fits)] at has
  show Block.wp X (.cond _ _ _) _ _
  unfold Block.wp
  rw [ite_eq_left (by
    have : (τ.regs.get r12).toNat < (Bits.ofNat 64 most).toNat := by rw [r12_, toNat_ofNat (by omega), toNat_ofNat (by omega)]; exact fits
    exact decide_eq_true this)]
  have w : Work X most input [] ((τ.set Gpr.r14 (.ofNat 64 (roomStart + most))).set Gpr.r15 1) := ⟨r12_, rfl, rfl, Nat.le_of_lt fits, has, by intro i b hb; simp at hb⟩
  refine addAll_wp w (by rw [room]; simp; omega) fun υ w₁ same₁ => ?_
  rw [List.nil_append] at w₁
  refine forEach_wp escaped_short w₁ (by rw [room]; omega) fun φ w₂ read₂ written₂ => ?_
  have long := flatMap_short escaped_short input
  refine addAll_wp w₂ (by rw [room, List.length_append]; omega) fun ψ w₃ same₃ => ?_
  have read' : ψ.read = input.length := by rw [same₃.read, read₂, same₁.read]; exact read
  refine sendOutput_wp w₃ (by rw [room, List.length_append, List.length_append]; omega) (by rw [same₃.written, written₂, same₁.written]; exact written.trans b.written) fun trace told => ?_
  rw [b.good_]
  rw [b.input_, read'] at told
  exact ⟨told, rfl⟩

/-- An input that is too long gets no page, and the process ends with 1. -/
theorem around_refuses {before behind : List Byte} (right : (around before behind).right = true) {input : List Byte} (long : most ≤ input.length) :
    EndsWell (some input) (around before behind).file fun trace status => Told true most [] trace ∧ status = .exited 1#8 := by
  refine Program.correct right fun X σ b => ?_
  have room : X.room = 8388608 := b.room.trans around_room
  have small : most = 1048576 := rfl
  show Block.wp X (aroundBlock before behind) _ σ
  unfold aroundBlock
  refine readAll_wp b.input_ b.read (by omega) fun τ read written r12_ _ => ?_
  rw [Nat.min_eq_right long] at read r12_
  show Block.wp X (.cond _ _ _) _ _
  unfold Block.wp
  rw [ite_eq_right (by rw [Test.holds, r12_, decide_eq_true_eq]; exact Nat.lt_irrefl _)]
  intro trace told
  rw [b.good_]
  rw [b.input_, read, written, b.written] at told
  exact ⟨told, rfl⟩

/-- The executable for what stands before the text and behind it, when it has all that the theorem asks for. -/
def makeAround (before behind : List UInt8) : Option (List Byte) :=
  if decide (before.length + behind.length ≤ 2 ^ 20) && (around (before.map toByte) (behind.map toByte)).right then some (around (before.map toByte) (behind.map toByte)).file else none

theorem makeAround_correct {before behind : List UInt8} {file : List Byte} (h : makeAround before behind = some file) {input : List Byte} (fits : input.length < most) :
    EndsWell (some input) file (Answers input (before.map toByte ++ escaped input ++ behind.map toByte)) := by
  unfold makeAround at h
  split at h
  · next ok =>
    have ⟨short, right⟩ := Bool.and_eq_true_iff.1 ok
    cases h
    exact around_correct right (by rw [List.length_map, List.length_map]; exact of_decide_eq_true short) fits
  · cases h

/-! ## Texts -/

/-- A byte that isn't ASCII stays what it is. -/
theorem translate_high {b : Byte} (h : 128 ≤ b.toNat) : translate escapes b = [b] := by
  have other (c : Byte) (low : c.toNat < 128) : (b == c) = false := by
    rw [beq_eq_false_iff_ne]; rintro rfl; omega
  have all : escapes.lookup b = none := by
    unfold escapes
    rw [List.lookup_cons, other 34 (by decide), List.lookup_cons, other 38 (by decide), List.lookup_cons, other 39 (by decide), List.lookup_cons, other 60 (by decide), List.lookup_cons,
      other 62 (by decide)]
    rfl
  rw [translate, all]; rfl

/-- The bytes of one character: one below 128 that says which character it is, or some from 128 on. -/
theorem utf8_bytes (c : Char) : (∃ b : UInt8, String.utf8EncodeChar c = [b] ∧ b.toNat = c.toNat ∧ c.toNat < 128) ∨ ∀ b ∈ String.utf8EncodeChar c, 128 ≤ b.toNat := by
  have is : String.utf8EncodeChar c = if c.toNat ≤ 127 then [UInt8.ofNat c.toNat] else if c.toNat ≤ 2047 then [UInt8.ofNat (c.toNat / 64 % 32 + 192), UInt8.ofNat (c.toNat % 64 + 128)] else
      if c.toNat ≤ 65535 then [UInt8.ofNat (c.toNat / 4096 % 16 + 224), UInt8.ofNat (c.toNat / 64 % 64 + 128), UInt8.ofNat (c.toNat % 64 + 128)] else
        [UInt8.ofNat (c.toNat / 262144 % 8 + 240), UInt8.ofNat (c.toNat / 4096 % 64 + 128), UInt8.ofNat (c.toNat / 64 % 64 + 128), UInt8.ofNat (c.toNat % 64 + 128)] := rfl
  rw [is]
  split
  · next low => exact .inl ⟨_, rfl, by rw [UInt8.toNat_ofNat']; omega, by omega⟩
  refine .inr fun b hb => ?_
  repeat' split at hb
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  · rcases hb with rfl | rfl <;> (rw [UInt8.toNat_ofNat']; omega)
  · rcases hb with rfl | rfl | rfl <;> (rw [UInt8.toNat_ofNat']; omega)
  · rcases hb with rfl | rfl | rfl | rfl <;> (rw [UInt8.toNat_ofNat']; omega)

/-- A character that React escapes is one byte in UTF-8, and no byte of a longer character is one of them. So escaping the bytes is escaping the text. -/
theorem escaped_text : ∀ text : List Char, escaped (inUtf8 text) = inUtf8 (escapeText text)
  | [] => rfl
  | c :: text => by
    have ih := escaped_text text
    have first : escaped (inUtf8 [c]) = inUtf8 (escapeText [c]) := by
      by_cases special : c ∈ ['"', '&', '\'', '<', '>']
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at special
        rcases special with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
      have plain : escapeText [c] = [c] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at special
        obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := special
        simp [escapeText]
      have one : inUtf8 [c] = (String.utf8EncodeChar c).map toByte := by simp [inUtf8]
      have stays (b : Byte) (h : b ∈ inUtf8 [c]) : translate escapes b = [b] := by
        rw [one] at h
        obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
        rcases utf8_bytes c with ⟨e, is, same, low⟩ | high
        · rw [is, List.mem_singleton] at hd
          subst hd
          have other (k : Char) (w : Byte) (isK : w.toNat = k.toNat) (no : c ≠ k) : (toByte d == w) = false := by
            rw [beq_eq_false_iff_ne]
            rintro rfl
            exact no (Char.toNat_inj.1 (same.symm.trans isK))
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at special
          obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := special
          have all : escapes.lookup (toByte d) = none := by
            unfold escapes
            rw [List.lookup_cons, other '"' 34 rfl h₁, List.lookup_cons, other '&' 38 rfl h₂, List.lookup_cons, other '\'' 39 rfl h₃, List.lookup_cons, other '<' 60 rfl h₄, List.lookup_cons,
              other '>' 62 rfl h₅]
            rfl
          rw [translate, all]; rfl
        · exact translate_high (high d hd)
      rw [plain, escaped]
      generalize inUtf8 [c] = bs at stays
      induction bs with
      | nil => rfl
      | cons b bs ih => rw [List.flatMap_cons, stays b (.head _), ih fun b h => stays b (.tail _ h)]; rfl
    have split (xs ys : List Char) : inUtf8 (xs ++ ys) = inUtf8 xs ++ inUtf8 ys := by simp [inUtf8]
    have cons : escapeText (c :: text) = escapeText [c] ++ escapeText text := by simp [escapeText]
    rw [cons, split, ← ih, ← first, show c :: text = [c] ++ text from rfl, split, escaped, escaped, escaped, List.flatMap_append]

end Executable
