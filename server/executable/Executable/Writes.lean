import Executable.Logic

/-!
# An executable that writes a text

`executable text` is a Linux executable for x86-64 that has `text` in it and writes it to standard output. `writes_correct` says that it does, in Rattle's model of the processor and of Linux. The proof
about the file follows the one of `X86Demo/Proofs/Correct.lean` there (Copyright 2026 Anthropic PBC, Apache License 2.0).
-/

namespace Executable

open X86 X86.User X86.User.Linux X86.User.WpEnv X86.Demo Gpr

/-- One round: writes what begins at RBX and has as many bytes as RBP says. Linux can take a part of it only. Then that is behind RBX, and the rest comes in the next round. -/
def round : Code :=
  [movSysno .write, movImm rdi 1, mov rsi rbx, mov rdx rbp, syscall] ++ ifNegative rax (Demo.exit 1) ++ [alu .add rbx rax, alu .sub rbp rax]

/-- Writes `length` bytes that begin at `start`, and ends the process. -/
def codeFor (start length : Nat) : Code := [movImm rbx (.ofNat 64 start), movImm rbp (.ofNat 64 length)] ++ repeatUntilZero rbp round ++ Demo.exit 0

/-- How long that code is when both numbers are small. `isRight` checks it. -/
def codeLength : Nat := 84

def textStart : Nat := base + headerSize + codeLength

/-- The program, and the text behind it. -/
def image (text : List Byte) : List Byte := assemble (codeFor textStart text.length) ++ text

/-- The whole file. -/
def bytesOf (text : List Byte) : List Byte := elf (image text)

def executable (text : List Byte) : File := .ofList (bytesOf text)

/-- What the theorem asks of a text: there is one, the code for it is as long as its addresses say, and the file ends below where the demo's header has its stack. -/
def isRight (text : List Byte) : Bool :=
  decide (text ≠ []) && Nat.beq (assemble (codeFor textStart text.length)).length codeLength && decide (fits (bytesOf text).length)

variable {X : Setting} {g : Table Gpr U64} {text : List Byte}

theorem goal_exit {trace : List (Event interface)} (e : X.text = text) (h : Wrote text trace) : (goal X.text).post trace (.exited ((0 : U64).slice 0 8)) :=
  ⟨h.1, h.2.trans e.symm, rfl⟩

/-- The loop, from any place in the text. -/
theorem round_goes {rest : Code} (small : X.file.length < 2 ^ 47) (start : base ≤ textStart) (held : X.file.drop (textStart - base) = text) :
    ∀ (n k : Nat) (g : Table Gpr U64), (text.drop k).length = n → 0 < n → g.get rbx = .ofNat 64 (textStart + k) → g.get rbp = .ofNat 64 n →
      (∀ g, Goes X text.length rest g (Wrote text)) → Goes X text.length (repeatUntilZero rbp round ++ rest) g (Wrote (text.take k)) := by
  intro n
  induction n using Nat.strongRecOn with | ind n ih => ?_
  intro k g hn pos hb hp last
  have total : (textStart - base) + text.length = X.file.length ∨ X.file.length ≤ textStart - base := by
    have := congrArg List.length held
    rw [List.length_drop] at this
    omega
  have fitsIn : textStart - base + k + n = X.file.length := by
    rw [List.length_drop] at hn
    rcases total with h | h
    · omega
    · have := congrArg List.length held
      rw [List.length_drop] at this
      omega
  refine .repeatUntilZero (by decide +kernel) fun tail again => ?_
  simp only [round, List.append_assoc, List.cons_append, List.nil_append]
  refine .movImm (.movImm (.sets .mov (.sets .mov ?_)))
  refine .write (bytes := text.drop k) (start := textStart + k) rfl rfl hb ?_ (fun e => by rw [e] at hn; simp at hn; omega) (by omega) ?_ (by omega)
    fun g' m least most took kept => ?_
  · rw [hn]; exact hp
  · rw [show textStart + k - base = (textStart - base) + k by omega, ← List.drop_drop, held, List.take_length]
  have hbx : g'.get rbx = .ofNat 64 (textStart + k) := kept rbx _ hb (by decide)
  have hbp : g'.get rbp = .ofNat 64 n := kept rbp _ hp (by decide)
  rw [hn] at most
  have wide : m < 2 ^ 47 := by omega
  refine .ifNegative (fun negative => ?_) fun _ => .alu (.alu ?_)
  · rw [took] at negative
    have := (BitVec.msb_eq_decide (Bits.ofNat 64 m)).symm.trans negative
    rw [Bits.ofNat, BitVec.toNat_ofNat, decide_eq_true_eq] at this
    omega
  have nextB : g'.get rbx + g'.get rax = .ofNat 64 (textStart + (k + m)) := by
    rw [hbx, took, Bits.ofNat, Bits.ofNat, Bits.ofNat, ← BitVec.ofNat_add, Nat.add_assoc]
  have nextP : g'.get rbp - g'.get rax = .ofNat 64 (n - m) := by
    rw [hbp, took]
    refine BitVec.eq_of_toNat_eq ?_
    rw [Bits.ofNat, Bits.ofNat, Bits.ofNat, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have written : text.take k ++ (text.drop k).take m = text.take (k + m) := (List.take_add ..).symm
  rw [written]
  refine again _ _ (fun more => ?_) fun none => ?_
  · have left : n - m ≠ 0 := fun e => more (nextP.trans (by rw [e]))
    exact ih (n - m) (by omega) (k + m) _ (by rw [List.length_drop] at hn ⊢; omega) (Nat.pos_of_ne_zero left) nextB nextP last
  · have all : n - m = 0 := by
      have e : (Bits.ofNat 64 (n - m)) = 0#64 := nextP.symm.trans none
      have := congrArg BitVec.toNat e
      rw [Bits.ofNat, BitVec.toNat_ofNat] at this
      simp at this
      omega
    have whole : text.take (k + m) = text := List.take_of_length_le (by rw [List.length_drop] at hn; omega)
    rw [whole]
    exact last _

/-- The whole program. -/
theorem code_goes (small : X.file.length < 2 ^ 47) (held : X.file.drop (textStart - base) = text) (some : text ≠ []) (is : X.text = text) :
    Goes X text.length (codeFor textStart text.length) g (Wrote []) := by
  simp only [codeFor, List.cons_append, List.nil_append]
  refine .movImm (.movImm ?_)
  exact round_goes small (by decide) held text.length 0 _ rfl (List.length_pos_iff.2 some) rfl rfl fun g => .exit (rest := []) fun _ h => goal_exit is h

theorem encodes_codeFor {start length : Nat} : (codeFor start length).all encodes = true := by
  simp only [codeFor, List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, by decide +kernel⟩, by decide +kernel⟩ <;>
    exact Option.isSome_iff_exists.2 (Encode.best_some (List.mem_filter.2 ⟨.head _, rfl⟩) (by kernel_rfl))

/-- What the proof goes by: a file with a header, this code and the text. The file is a variable here, so that nobody computes its bytes. -/
structure IsFile (text file : List Byte) : Prop where
  some : text ≠ []
  parsed : Elf.parse (.ofList file) = Option.some (Demo.image (.ofList file))
  length : file.length = 260 + text.length
  small : 9 * file.length + 2 ^ 22 < 0x555555554000
  drop : file.drop (textStart - base) = text
  parts : ∃ before behind, file = before ++ assemble (codeFor textStart text.length) ++ behind ∧ behind.length = text.length ∧ (codeFor textStart text.length).all encodes = true
  code : (assemble (codeFor textStart text.length)).length = codeLength

theorem IsFile.correct {text file : List Byte} (f : IsFile text file) {h : Host} {launch : Launch} {world : World interface Unit} (ready : Ready h launch world) :
    Correct x86Isa h .any .alone world (.ofList file) launch fun _ => Prints text := by
  obtain ⟨good, valid, writes, exits, output, rfl⟩ := ready
  have parsed := f.parsed
  have ok : loadable (.ofList file) launch = true := by rw [loadable, parsed, valid]; rfl
  refine ⟨(startExists _ _ _ _ _ 1#64 () good ok (by decide) rfl).imp fun _ => And.left, ?_⟩
  rintro ⟨s, _, _⟩ ⟨⟨⟨⟨g, _, _⟩, _, pages, _⟩, l, rfl, wellFormed⟩, -, ⟨⟩⟩
  obtain rfl : File.ofList file = g := l.parsed.1.symm
  cases parsed.symm.trans l.parsed.2
  cases l.interpreter.static rfl
  cases l.placed.2 rfl
  have apart := wellFormed.spaceApart rfl
  let X : Setting := ⟨h.config, .alone, pages.space.footprint, file, f.small, text⟩
  refine Halts.total (X := X) ?_ pages.space.footprint_valid (ProcessImage.alone _ ()) ProcessImage.ready l.regs.plain (ProcessImage.plain ⟨writes, exits⟩ output)
  have entry : 0 + (base + headerSize) = base + (file.length - text.length) - (assemble (codeFor textStart text.length)).length := by
    rw [f.code, f.length, Nat.add_sub_cancel]; decide
  rw [intRegs, l.regs.rip.trans (congrArg _ entry)]
  have mapped {kind : AccessKind} (use : usable false true kind = true) : PointsTo pages.space pages.space.footprint _ kind base file :=
    l.holds (la := base) apart rfl (.head _) rfl use fun k b found => by
      have ⟨within, _⟩ := List.getElem?_eq_some_iff.1 found
      exact ⟨covers_offset within, (code_byte within).trans (by simp [get_ofList, found])⟩
  have below : file.length < 2 ^ 47 := by have := f.small; omega
  exact code_goes (X := X) below f.drop f.some rfl f.parts _ _ ⟨apart, mapped rfl, mapped rfl, rfl, rfl⟩

theorem isFile {text : List Byte} (right : isRight text = true) : IsFile text (bytesOf text) := by
  obtain ⟨⟨some, long⟩, small⟩ : (text ≠ [] ∧ (assemble (codeFor textStart text.length)).length = codeLength) ∧ fits (bytesOf text).length := by
    simpa [isRight, Nat.beq_eq] using right
  unfold bytesOf elf Executable.image at *
  have header (n : Nat) : (Demo.header n).length = headerSize := rfl
  have whole : (Demo.header (headerSize + (assemble (codeFor textStart text.length) ++ text).length) ++ (assemble (codeFor textStart text.length) ++ text)).length =
      headerSize + (assemble (codeFor textStart text.length) ++ text).length := by rw [List.length_append, header]
  generalize is : Demo.header _ ++ (assemble (codeFor textStart text.length) ++ text) = file at small whole ⊢
  have length : file.length = 260 + text.length := by rw [whole, List.length_append, long]; unfold headerSize codeLength; omega
  refine ⟨some, parse_image (congrArg File.ofList is.symm) whole.symm (whole ▸ small), length, ?_, ?_, ⟨_, _, by rw [← is, List.append_assoc], rfl, encodes_codeFor⟩, long⟩
  · simp only [fits, base, stackSize, stackTop, ELF_ET_DYN_BASE, pageBytes] at small
    omega
  · rw [← is, ← List.append_assoc]
    refine List.drop_left' ?_
    rw [List.length_append, header, long]; rfl

/-- Whatever text it is made for, and however Linux loads the executable and takes its writes: in every fair run it writes the text to standard output, does nothing else, and exits with 0. -/
theorem writes_correct {text : List Byte} (right : isRight text = true) {h : Host} {launch : Launch} {world : World interface Unit} (ready : Ready h launch world) :
    Correct x86Isa h .any .alone world (executable text) launch fun _ => Prints text := (isFile right).correct ready

end Executable
