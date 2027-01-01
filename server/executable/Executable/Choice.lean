import Executable.Greeting
import Executable.Page
import Facts.Check.Written

/-!
# A page that is a function of a text

`Facts.Writes.Written` is what a page writes for a text from outside: a tree of questions whether the text is this or that one, with pieces of a text at its ends, constant ones and the one from outside.
`choiceBlock` is a program for such a tree, and `choice_correct` says that it writes what the tree says, for every input.

`makeFor src` runs a script with an unknown text, takes the tree that comes out, and makes the executable for it. `makeFor_correct` is the theorem about both: for every text, the script writes some text in
the engine of each browser, and the executable writes the same bytes when it gets that text from standard input. Between JavaScript and machine code there is the function `Written.of`, and nothing else
(spec 080 FR4, FR5, FR6).
-/

namespace Executable

open X86 X86.User X86.User.Linux X86.User.WpEnv X86.Demo Gpr

/-! ## Comparing the input with a text -/

/-- Whether the input has these bytes from the `k`th on, and no others behind them. R13 is 1 then, and 0 otherwise. RSI is the address of the next byte. -/
def compareFrom : List Byte → Block
  | [] => .skip
  | b :: bytes => .load rbx rsi 0 ++ .cond (.is rbx (b.zext 64)) (.alu .add rsi Gpr.r15 ++ compareFrom bytes) (.put r13 0)

/-- R13 is 1 when the input is this text, and 0 otherwise. -/
def compareInput (bytes : List Byte) : Block :=
  .put r13 1 ++ .cond (.is r12 (.ofNat 64 bytes.length)) (.put rsi (.ofNat 64 roomStart) ++ compareFrom bytes) (.put r13 0)

variable {X : Setting} {start : Nat} {input out : List Byte} {σ : Now} {Q : Now → Prop}

/-- Registers that say nothing of the work change nothing of it. -/
theorem Work.set (w : Work X start input out σ) {r : Gpr} {v : U64} (h : [Gpr.r12, Gpr.r14, Gpr.r15].contains r = false) : Work X start input out (σ.set r v) := by
  have other (q : Gpr) (hq : [Gpr.r12, Gpr.r14, Gpr.r15].contains q = true) : (σ.regs.set r v).get q = σ.regs.get q := by
    have : q ≠ r := by rintro rfl; rw [h] at hq; cases hq
    rw [Table.get_set]; simp [this]
  exact ⟨(other Gpr.r12 rfl).trans w.r12, (other Gpr.r14 rfl).trans w.r14, (other Gpr.r15 rfl).trans w.r15, w.before, w.input, w.out⟩

theorem compareFrom_wp : ∀ {bytes : List Byte} {k : Nat} {σ : Now} {Q : Now → Prop}, Work X start input out σ → start ≤ X.room → σ.regs.get rsi = .ofNat 64 (roomStart + k) → σ.regs.get r13 = 1 →
    input.length = k + bytes.length →
    (∀ τ, Work X start input out τ → τ.regs.get r13 = (if input.drop k = bytes then 1 else 0) → τ.read = σ.read → τ.written = σ.written → Q τ) → (compareFrom bytes).wp X Q σ
  | [], k, σ, Q, w, _, _, r13_, size, then_ => by
    have : input.drop k = [] := List.drop_eq_nil_of_le (by rw [size]; exact Nat.le_refl _)
    exact then_ σ w (by rw [this, ite_eq_left rfl]; exact r13_) rfl rfl
  | b :: bytes, k, σ, Q, w, room, rsi_, r13_, size, then_ => by
    have begin_ : roomStart = 1073741824 := rfl
    have high := X.short
    have before := w.before
    rw [List.length_cons] at size
    have inside : k < input.length := by omega
    have here := List.getElem?_eq_getElem inside
    have byte : σ.room k = input[k] := by have := w.input k _ here; rwa [Nat.zero_add] at this
    have address : (σ.regs.get rsi + 0).toNat = roomStart + k := by rw [rsi_, show (0 : U64) = .ofNat 64 0 from rfl, add_ofNat, toNat_ofNat (by omega)]; omega
    have split : input.drop k = input[k] :: input.drop (k + 1) := List.drop_eq_getElem_cons inside
    refine ⟨input[k], by rw [address, byteAt_room (by omega), byte], ?_⟩
    have w' : Work X start input out (σ.set rbx (input[k].zext 64)) := w.set rfl
    show Block.wp X (.cond _ _ _) _ _
    unfold Block.wp
    split
    · next same =>
      have same : input[k] = b := zext_inj (of_decide_eq_true same)
      have step : Work X start input out ((σ.set rbx (input[k].zext 64)).set rsi (σ.regs.get rsi + σ.regs.get Gpr.r15)) := w'.set rfl
      refine compareFrom_wp (k := k + 1) step room ?_ r13_ (by omega) fun τ h is read written => then_ τ h ?_ read written
      · show σ.regs.get rsi + σ.regs.get Gpr.r15 = _
        rw [rsi_, w.r15, show (1#64 : U64) = .ofNat 64 1 from rfl, add_ofNat]; rfl
      · rw [is, split, same]
        by_cases e : input.drop (k + 1) = bytes
        · rw [ite_eq_left e, ite_eq_left (by rw [e])]
        · rw [ite_eq_right e, ite_eq_right (fun c => e (List.cons.inj c).2)]
    · next other =>
      have other : input[k] ≠ b := fun e => other (decide_eq_true (by rw [← e]; rfl))
      refine then_ _ (w'.set rfl) ?_ rfl rfl
      rw [split, ite_eq_right (fun c => other (List.cons.inj c).1)]; rfl

theorem compareInput_wp {bytes : List Byte} (w : Work X start input out σ) (room : start ≤ X.room) (short : bytes.length < 2 ^ 64)
    (then_ : ∀ τ, Work X start input out τ → τ.regs.get r13 = (if input = bytes then 1 else 0) → τ.read = σ.read → τ.written = σ.written → Q τ) : (compareInput bytes).wp X Q σ := by
  have high := X.short
  have before := w.before
  have w' : Work X start input out (σ.set r13 1) := w.set rfl
  show Block.wp X (.cond _ _ _) _ _
  unfold Block.wp
  split
  · next same =>
    have same : input.length = bytes.length := by
      have : Bits.ofNat 64 input.length = Bits.ofNat 64 bytes.length := w.r12.symm.trans (of_decide_eq_true same)
      exact (ofNat_inj (by omega) short).1 this
    refine compareFrom_wp (k := 0) (w'.set (r := rsi) (v := .ofNat 64 roomStart) rfl) room rfl rfl (by omega) fun τ h is read written => then_ τ h ?_ read written
    rw [is, List.drop_zero]
  · next other =>
    have other : input ≠ bytes := fun e => other (decide_eq_true (by rw [← e]; exact w.r12))
    refine then_ _ (w'.set rfl) ?_ rfl rfl
    rw [ite_eq_right other]; rfl

/-! ## The bytes of the page -/

/-- A piece of the output, in bytes. -/
inductive Part where
  | always (bytes : List Byte)
  /-- the input -/
  | input
  /-- the input as React escapes it -/
  | escaped

def Part.of (input : List Byte) : Part → List Byte
  | .always bytes => bytes
  | .input => input
  | .escaped => Executable.escaped input

def partsOf (input : List Byte) (ps : List Part) : List Byte := ps.flatMap (Part.of input)

/-- How many bytes some parts have at most, when the input has less than `most`. -/
def longest : List Part → Nat
  | [] => 0
  | .always bytes :: ps => bytes.length + longest ps
  | .input :: ps => most + longest ps
  | .escaped :: ps => most * 6 + longest ps

theorem partsOf_short {input : List Byte} (fits : input.length ≤ most) : ∀ ps : List Part, (partsOf input ps).length ≤ longest ps
  | [] => Nat.le_refl _
  | .always bytes :: ps => by
    have := partsOf_short fits ps
    show (bytes ++ partsOf input ps).length ≤ bytes.length + _
    rw [List.length_append]; omega
  | .input :: ps => by
    have := partsOf_short fits ps
    show (input ++ partsOf input ps).length ≤ most + _
    rw [List.length_append]; omega
  | .escaped :: ps => by
    have := partsOf_short fits ps
    have := flatMap_short escaped_short input
    show (escaped input ++ partsOf input ps).length ≤ most * 6 + _
    rw [List.length_append]; unfold escaped; omega

/-- Puts some parts behind the output. -/
def putParts : List Part → Block
  | [] => .skip
  | .always bytes :: ps => addAll bytes ++ putParts ps
  | .input :: ps => forEach [] ++ putParts ps
  | .escaped :: ps => forEach escapes ++ putParts ps

theorem putParts_wp : ∀ {ps : List Part} {out : List Byte} {σ : Now} {Q : Now → Prop}, Work X start input out σ → input.length ≤ most → start + out.length + longest ps ≤ X.room →
    (∀ τ, Work X start input (out ++ partsOf input ps) τ → τ.read = σ.read → τ.written = σ.written → Q τ) → (putParts ps).wp X Q σ
  | [], out, σ, Q, w, _, _, then_ => then_ σ (by rw [show partsOf input [] = [] from rfl, List.append_nil]; exact w) rfl rfl
  | .always bytes :: ps, out, σ, Q, w, fits, room, then_ => by
    have room : start + out.length + (bytes.length + longest ps) ≤ X.room := room
    refine addAll_wp w (by omega) fun τ h same => putParts_wp h fits (by rw [List.length_append]; omega) fun υ k read written => then_ υ ?_ (read.trans same.read) (written.trans same.written)
    show Work X start input (out ++ (bytes ++ partsOf input ps)) υ
    rw [← List.append_assoc]; exact k
  | .input :: ps, out, σ, Q, w, fits, room, then_ => by
    have room : start + out.length + (most + longest ps) ≤ X.room := room
    have one (b : Byte) : translate [] b = [b] := rfl
    have itself : input.flatMap (translate []) = input := by rw [show translate [] = fun b : Byte => [b] from funext one, List.flatMap_singleton']
    refine forEach_wp (most := 1) (fun b => by rw [one]; exact Nat.le_refl _) w (by omega) fun τ h read written => ?_
    rw [itself] at h
    refine putParts_wp h fits (by rw [List.length_append]; omega) fun υ k read' written' => then_ υ ?_ (read'.trans read) (written'.trans written)
    show Work X start input (out ++ (input ++ partsOf input ps)) υ
    rw [← List.append_assoc]; exact k
  | .escaped :: ps, out, σ, Q, w, fits, room, then_ => by
    have room : start + out.length + (most * 6 + longest ps) ≤ X.room := room
    have short := flatMap_short escaped_short input
    refine forEach_wp (most := 6) escaped_short w (by omega) fun τ h read written => ?_
    refine putParts_wp h fits (by rw [List.length_append]; omega) fun υ k read' written' => then_ υ ?_ (read'.trans read) (written'.trans written)
    show Work X start input (out ++ (escaped input ++ partsOf input ps)) υ
    rw [← List.append_assoc]; exact k

/-! ## The questions -/

/-- A page as a function of the bytes of the input. -/
inductive Tree where
  | text (ps : List Part)
  /-- whether the input is this one -/
  | is (bytes : List Byte) (yes no : Tree)

def Tree.of (input : List Byte) : Tree → List Byte
  | .text ps => partsOf input ps
  | .is bytes yes no => if input = bytes then yes.of input else no.of input

/-- How many bytes the longest page has, and how many the longest text that is compared. -/
def Tree.longest : Tree → Nat
  | .text ps => Executable.longest ps
  | .is bytes yes no => max bytes.length (max yes.longest no.longest)

def Tree.block : Tree → Block
  | .text ps => putParts ps
  | .is bytes yes no => compareInput bytes ++ .cond (.is r13 1) yes.block no.block

theorem Tree.block_wp : ∀ {t : Tree} {σ : Now} {Q : Now → Prop}, Work X start input [] σ → input.length ≤ most → start + t.longest ≤ X.room →
    (∀ τ, Work X start input (t.of input) τ → τ.read = σ.read → τ.written = σ.written → Q τ) → t.block.wp X Q σ
  | .text ps, σ, Q, w, fits, room, then_ => putParts_wp w fits room then_
  | .is bytes yes no, σ, Q, w, fits, room, then_ => by
    have high := X.short
    have room : start + max bytes.length (max yes.longest no.longest) ≤ X.room := room
    refine compareInput_wp (bytes := bytes) w (by omega) (by omega) fun τ h is read written => ?_
    show Block.wp X (.cond _ _ _) _ _
    unfold Block.wp
    by_cases same : input = bytes
    · rw [ite_eq_left same] at is
      rw [ite_eq_left (show Test.holds τ.regs (.is r13 1) = true from decide_eq_true is)]
      refine Tree.block_wp h fits (by omega) fun υ k read' written' => then_ υ ?_ (read'.trans read) (written'.trans written)
      rw [Tree.of, ite_eq_left same]; exact k
    · rw [ite_eq_right same] at is
      rw [ite_eq_right (show ¬ Test.holds τ.regs (.is r13 1) = true by rw [Test.holds, is]; decide)]
      refine Tree.block_wp h fits (by omega) fun υ k read' written' => then_ υ ?_ (read'.trans read) (written'.trans written)
      rw [Tree.of, ite_eq_right same]; exact k

/-! ## The executable -/

def choiceBlock (t : Tree) : Block :=
  readAll most ++ .cond (.below r12 (.ofNat 64 most)) .skip (.exit 1) ++ .put Gpr.r14 (.ofNat 64 (roomStart + most)) ++ .put Gpr.r15 1 ++ t.block ++ sendOutput most

/-- As many pages of memory as the input and the longest page need. -/
def choice (t : Tree) : Program where
  text := []
  pages := (most + t.longest) / pageBytes + 1
  block := choiceBlock t

/-- spec 080 FR6: for every input, the file writes what the tree says. -/
theorem choice_correct {t : Tree} (right : (choice t).right = true) {input : List Byte} (fits : input.length < most) : EndsWell (some input) (choice t).file (Answers input (t.of input)) := by
  refine Program.correct right fun X σ b => ?_
  have room : most + t.longest ≤ X.room := by
    rw [b.room]
    show most + t.longest ≤ ((most + t.longest) / 4096 + 1) * 4096
    omega
  have small : most = 1048576 := rfl
  show Block.wp X (choiceBlock t) _ σ
  unfold choiceBlock
  refine readAll_wp b.input_ b.read (by omega) fun τ read written r12_ has => ?_
  rw [Nat.min_eq_left (Nat.le_of_lt fits)] at read r12_
  rw [List.take_of_length_le (Nat.le_of_lt fits)] at has
  show Block.wp X (.cond _ _ _) _ _
  unfold Block.wp
  rw [ite_eq_left (by
    have : (τ.regs.get r12).toNat < (Bits.ofNat 64 most).toNat := by rw [r12_, toNat_ofNat (by omega), toNat_ofNat (by omega)]; exact fits
    exact decide_eq_true this)]
  have w : Work X most input [] ((τ.set Gpr.r14 (.ofNat 64 (roomStart + most))).set Gpr.r15 1) := ⟨r12_, rfl, rfl, Nat.le_of_lt fits, has, by intro i b hb; simp at hb⟩
  refine Tree.block_wp w (Nat.le_of_lt fits) room fun υ w₁ read₁ written₁ => ?_
  have long : (t.of input).length ≤ t.longest := by
    clear w₁ w room right b
    induction t with
    | text ps => exact partsOf_short (Nat.le_of_lt fits) ps
    | is bytes yes no ihy ihn =>
      rw [Tree.of, Tree.longest]
      split <;> omega
  have read' : υ.read = input.length := by rw [read₁]; exact read
  refine sendOutput_wp w₁ (by omega) (by rw [written₁]; exact written.trans b.written) fun trace told => ?_
  rw [b.good_]
  rw [b.input_, read'] at told
  exact ⟨told, rfl⟩

/-! ## From texts to bytes -/

/-- A text in UTF-8. -/
def utf8 (s : String) : List Byte := s.toUTF8.data.toList.map toByte

theorem utf8_append (s t : String) : utf8 (s ++ t) = utf8 s ++ utf8 t := by
  show ((s.toByteArray ++ t.toByteArray).data.toList).map toByte = _
  rw [ByteArray.data_append, Array.toList_append, List.map_append]; rfl

theorem utf8_empty : utf8 "" = [] := rfl

theorem utf8_inj {s t : String} (h : utf8 s = utf8 t) : s = t := by
  have same : s.toByteArray.data.toList = t.toByteArray.data.toList := (List.map_inj_right (f := toByte) fun a b e => UInt8.toBitVec_inj.1 e).1 h
  exact String.toByteArray_inj.1 (ByteArray.ext (Array.toList_inj.1 same))

/-- The bytes of a text are those of its characters. -/
theorem utf8_chars (s : String) : utf8 s = inUtf8 s.toList := by
  obtain ⟨cs, rfl⟩ := s.exists_eq_ofList
  show ((String.ofList cs).toByteArray.data.toList).map toByte = _
  rw [String.toByteArray_ofList, String.toList_ofList]
  unfold inUtf8 List.utf8Encode
  simp

/-- Escaping the bytes of a text is escaping the text. -/
theorem escaped_utf8 (s : String) : escaped (utf8 s) = utf8 (Facts.escapeText s) := by
  rw [utf8_chars, utf8_chars, escaped_text, Facts.escapeText, String.toList_ofList]; rfl

open Facts.Writes in
/-- The parts of a page, in bytes. -/
def partOf : Facts.Writes.Piece → Part
  | .always s => .always (utf8 s)
  | .text => .input
  | .escaped => .escaped

open Facts.Writes in
/-- What a page writes, as a function of the bytes of its text. -/
def treeOf : Written → Tree
  | .text ps => .text (ps.map partOf)
  | .is s yes no => .is (utf8 s) (treeOf yes) (treeOf no)

open Facts.Writes in
theorem partsOf_utf8 (t : String) : ∀ ps : List Facts.Writes.Piece, partsOf (utf8 t) (ps.map partOf) = utf8 (joined t ps)
  | [] => rfl
  | .always s :: ps => by
    show utf8 s ++ partsOf (utf8 t) (ps.map partOf) = _
    rw [partsOf_utf8 t ps, ← utf8_append]; rfl
  | .text :: ps => by
    show utf8 t ++ partsOf (utf8 t) (ps.map partOf) = _
    rw [partsOf_utf8 t ps, ← utf8_append]; rfl
  | .escaped :: ps => by
    show escaped (utf8 t) ++ partsOf (utf8 t) (ps.map partOf) = _
    rw [partsOf_utf8 t ps, escaped_utf8, ← utf8_append]; rfl

open Facts.Writes in
/-- Both functions are the same one: for a text, the bytes are those of what the page writes for it. -/
theorem treeOf_utf8 (t : String) : ∀ w : Written, (treeOf w).of (utf8 t) = utf8 (w.of t)
  | .text ps => partsOf_utf8 t ps
  | .is s yes no => by
    rw [treeOf, Tree.of, Written.of]
    by_cases same : t = s
    · rw [ite_eq_left (by rw [same]), ite_eq_left same]; exact treeOf_utf8 t yes
    · rw [ite_eq_right (fun e => same (utf8_inj e)), ite_eq_right same]; exact treeOf_utf8 t no

/-! ## From a script to an executable -/

/-- The executable for a script that gets a text, and what it writes. -/
def makeFor (src : Facts.Source) : Except String (List Byte × Facts.Writes.Written) :=
  match Facts.Writes.inEach (Facts.budgetFor src) src with
  | .error why => .error why
  | .ok w => match (choice (treeOf w)).right with
    | true => .ok ((choice (treeOf w)).file, w)
    | false => .error "the page is too large for the executable"

/-- spec 080 FR4, FR5, FR6: for every text of less than 1 MB, the script writes the text `w.of t` in the engine of each browser, and comes to its end, when it gets `t` from `answer()`; and the
executable writes the same bytes, and ends with 0, when it gets the bytes of `t` from standard input. -/
theorem makeFor_correct {src : Facts.Source} {file : List Byte} {w : Facts.Writes.Written} (h : makeFor src = .ok (file, w)) :
    Facts.Writes.Prints src w.of ∧ ∀ t : String, (utf8 t).length < most → EndsWell (some (utf8 t)) file (Answers (utf8 t) (utf8 (w.of t))) := by
  unfold makeFor at h
  split at h
  · cases h
  next w' hw =>
  split at h
  case h_2 => cases h
  next right =>
  cases h
  exact ⟨Facts.Writes.written_prints hw, fun t fits => treeOf_utf8 t w ▸ choice_correct right fits⟩

end Executable
