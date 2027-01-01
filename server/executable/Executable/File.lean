import Executable.Block

/-!
# A program as a file

`Program.file` puts a header for Linux, some constant texts and the machine code of a `Block` into one file. `Program.correct` says: what `Block.wp` promises of the program is so for every fair run of that
file, however Linux loads it. The proof about the header follows the one of `X86Demo/Proofs/Correct.lean` in Rattle's x86 model (Copyright 2026 Anthropic PBC, Apache License 2.0).
-/

namespace Executable.Run

open X86 X86.User X86.User.Linux X86.User.WpEnv X86.Demo

structure Program where
  /-- what never changes, at `textStart` -/
  text : List Byte
  /-- how many pages it can change -/
  pages : Nat
  block : Block

def textStart : Nat := base + headerSize

/-- 64-bit, little-endian, version 1. Two segments: the whole file, to read and run, and the room, to read and write, which Linux fills with zeros. -/
def fileHeader (size text room : Nat) : List Byte :=
  0x7F :: ascii "ELF" ++ [2, 1, 1] ++ .replicate 9 0 ++ fields 2 [ET_EXEC, EM_X86_64] ++ fields 4 [1] ++ fields 8 [base + headerSize + text, 64, 0] ++ fields 4 [0] ++ fields 2 [64, 56, 2, 0, 0, 0] ++
    segment 0b101 base size size ++ segment 0b110 roomStart 0 room

def Program.room (p : Program) : Nat := p.pages * pageBytes

def Program.size (p : Program) : Nat := headerSize + p.text.length + (assemble p.block.code).length

def Program.file (p : Program) : List Byte := fileHeader p.size p.text.length p.room ++ p.text ++ assemble p.block.code

/-- What the theorem asks of a program. Whoever makes an executable checks it. -/
def Program.right (p : Program) : Bool :=
  p.block.right && p.block.code.all encodes && decide (0 < p.pages) && decide (base + p.size ≤ roomStart) && decide (roomStart + p.room ≤ 2 ^ 46)

/-! ## The header -/

def roomSegment (room : Nat) : Elf.Segment := ⟨roomStart, room, 0, 0, true, true, false⟩

def image (f : File) (text room : Nat) : Elf := ⟨.exec, base + headerSize + text, [codeSegment f, roomSegment room], [], [4096, 4096], base + 64, 2, false, none⟩

theorem parse_image {size text pages : Nat} {code : List Byte} {f : File} (is : f = .ofList (fileHeader size text (pages * pageBytes) ++ code)) (whole : size = f.size) (small : base + size ≤ roomStart)
    (inside : headerSize + text ≤ size) (more : 0 < pages) (high : roomStart + pages * pageBytes ≤ 2 ^ 46) : Elf.parse f = some (image f text (pages * pageBytes)) := by
  generalize room_ : pages * pageBytes = room at is high ⊢
  have start : roomStart = 1073741824 := rfl
  have head : headerSize = 176 := rfl
  have full : 0 < room ∧ room % 4096 = 0 := by unfold pageBytes at room_; omega
  unfold base roomStart at small
  unfold roomStart at high
  have big : size = 176 + code.length := whole.trans (is ▸ List.length_append)
  have words : [24, 32, 72, 80, 96, 104, 112, 128, 136, 152, 160, 168].map (f.bytes · 8) =
      [base + headerSize + text, 64, 0, base, size, size, 4096, 0, roomStart, 0, room, 4096].map fun v => (Bits.ofNat 64 v).toBytes := by
    simp only [is, File.bytes, funext (get_ofList _)]
    kernel_rfl
  have others : ([f.uint 0 6, f.uint 16 2, f.uint 18 2, f.uint 54 2, f.uint 56 2, f.uint 64 4, f.uint 120 4], f.get 68, f.get 124) = ([0x0102464C457F, 2, 62, 56, 2, 1, 1], 5#8, 6#8) := by
    simp only [is, File.uint, File.bytes, funext (get_ofList _)]
    kernel_rfl
  simp only [File.uint, List.map_cons, List.cons.injEq, Prod.mk.injEq] at words others
  have headers : Elf.programHeaders f = Option.some [⟨1, 4096, codeSegment f⟩, ⟨1, 4096, roomSegment room⟩] := by
    simp [Elf.programHeaders, Elf.phoff, Elf.ProgramHeader.parse, File.uint, List.range_succ, words, others, ofBytes_toBytes, codeSegment, roomSegment, ← whole, Bits.bit, Elf.phentsize, base, start]
    omega
  have ordered : Elf.ordered Elf.Kind.exec.lowest [codeSegment f, roomSegment room] = true := by
    simp only [Elf.ordered, Elf.Segment.pageStart, Elf.Segment.pageEnd, Elf.Kind.lowest, leb_iff, and_true, codeSegment, roomSegment, pageBytes, Bool.and_eq_true, ← whole, start]
    omega
  have plain : Elf.mappings [codeSegment f, roomSegment room] = [codeSegment f, roomSegment room] := by
    have apart := (Elf.ordered_cons.1 (Elf.ordered_cons.1 ordered).2).1
    have gone : ((codeSegment f).above (roomSegment room).pageEnd).memSize = 0 := by
      simp only [Elf.Segment.above, Elf.Segment.pageEnd, codeSegment, roomSegment, leb_iff, pageBytes, ← whole, start]
      rw [ite_eq_right (by omega)]
      exact Nat.sub_eq_zero_of_le (by omega)
    have code : (codeSegment f).over [] = [codeSegment f] := by simp [Elf.Segment.over, Elf.Segment.parts, codeSegment, ← whole, show size ≠ 0 by omega]
    simp only [Elf.mappings, List.foldl, code]
    simp only [Elf.Segment.over, List.map, Elf.Segment.below, leb_iff, apart, List.filter_append]
    rw [List.filter_cons_of_neg (a := Elf.Segment.above ..) (by simp [gone])]
    simp [Elf.Segment.parts, codeSegment, roomSegment, ← whole, show size ≠ 0 by omega, show room ≠ 0 by omega]
  have filled : (roomSegment room).isEmpty = false := by simp [Elf.Segment.isEmpty, roomSegment]; omega
  have fits : (image f text room).fitsWith 0 := by
    have : vdsoRoom + maxShift ≤ taskSize / 6 ∧ vdsoRoom + 2 ^ 46 + 2 ^ 20 ≤ taskSize / 6 * 5 := by decide
    have some_ : 0x400000 + size ≤ 1073741824 := small
    simp only [Elf.fitsWith, Bool.and_eq_true, leb_iff, beq_iff_eq]
    simp only [Elf.stop, image, reduceCtorEq, ite_false, codeSegment, roomSegment, Elf.Segment.pageEnd, List.foldl, pageBytes, ← whole, start] at this high ⊢
    omega
  simp only [Elf.parse, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.filter_eq_some_iff, fits, and_true]
  simp [Elf.isElf, Elf.Kind.parse, Elf.ofHeaders, Elf.phoff, File.uint, image, Elf.ProgramHeader.isLoad, Elf.ProgramHeader.isInterpreter, Elf.ProgramHeader.isStack, PT_INTERP, PT_GNU_STACK, ofBytes_toBytes,
    words, others, headers, ordered, plain, filled]
  simp [Elf.Segment.valid, Elf.Segment.inFile, Elf.Segment.addrOfOffset, Elf.firstSegmentOk, codeSegment, roomSegment, ← whole, show 64 < size by omega, pageBytes, base, headerSize, Elf.Segment.pageEnd, start]
  omega

/-! ## The whole file -/

/-- What is taken for granted of Linux, of how the program is started, and of the world around it. With an `input`, standard input is open and gives it, in pieces of any size. -/
structure Ready (input : Option (List Byte)) (h : Host) (launch : Launch) (world : World interface (List Byte)) : Prop where
  settingsValid : h.settings.valid
  launchValid : launch.valid
  mayWrite : launch.seccomp.Passes .write
  mayExit : launch.seccomp.Passes .exit_group
  outputOpen : 1 ∈ launch.descriptors
  mayRead : input.isSome = true → launch.seccomp.Passes .read ∧ 0 ∈ launch.descriptors
  talks : world = .talks input

/-- In every fair run of the file the process ends, and `good` says what has happened until then and how it ended. -/
def EndsWell (input : Option (List Byte)) (file : List Byte) (good : List (Event interface) → ExitStatus → Prop) : Prop :=
  ∀ h launch world, Ready input h launch world → Correct x86Isa h .any .alone world (.ofList file) launch fun _ => good

/-- What a program can count on when it starts: its constant texts are at `textStart`, nothing has been read or written, and a room that it can change. -/
structure Program.Begins (p : Program) (X : Setting) (input : Option (List Byte)) (good : List (Event interface) → ExitStatus → Prop) (σ : Now) : Prop where
  input_ : X.input = input
  good_ : X.good = good
  room : X.room = p.room
  text : ∀ room i b, p.text[i]? = some b → X.byteAt room (textStart + i) = some b
  short : textStart + p.text.length ≤ roomStart
  read : σ.read = 0
  written : σ.written = []

/-- A page whose first bytes are in the room belongs to it, and the loader has mapped it as an ordinary one. -/
theorem room_kept {boot : Boot} {launch : Launch} {x : ProcessImage} {X : Setting} {f : File} (l : x.Valid boot f launch) (base_ : x.program.base = 0) (is : roomSegment X.room ∈ x.program.elf.segments)
    (start count : U64) (low : roomStart ≤ start.toNat) (high : start.toNat + count.toNat ≤ roomStart + X.room) : (x.state boot launch).freedUnder (Linux.room start count) = [] := by
  refine List.filter_eq_nil_iff.2 fun page found => ?_
  have begin_ : roomStart = 1073741824 := rfl
  have ⟨k, within, e⟩ := List.mem_range'.1 found
  by_cases none : count.toNat = 0
  · simp [pagesUnder, Linux.room, none, nowhere] at within
  have pages : pagesUnder (Linux.room start count) = ⟨start.toNat / 4096, (start.toNat % 4096 + count.toNat + 4096 - 1) / 4096⟩ := by
    simp [pagesUnder, Linux.room, none, PageRange.around, pageOf, pagesFor, pageBytes]
  rw [pages] at within e
  simp only at within e
  have inside : (roomSegment X.room).contains (page * pageBytes) = true := by
    simp only [Elf.Segment.contains, Elf.Segment.pageStart, Elf.Segment.pageEnd, roomSegment, pageBytes, Bool.and_eq_true, leb_iff, ltb_iff]
    omega
  have ⟨frame, mapped, _⟩ := l.segments _ _ is inside
  rw [base_, Nat.zero_add, Nat.mul_div_cancel _ (by decide)] at mapped
  have state : ((x.state boot launch).pages.get page) = some ⟨frame, true, true, false, .normal⟩ := mapped
  rw [MmState.lazyFree, state]
  simp [roomSegment]

/-- spec 080 FR6: for every program, what `wp` promises is so in every fair run of its file. -/
theorem Program.correct {p : Program} (right : p.right = true) {input : Option (List Byte)} {good : List (Event interface) → ExitStatus → Prop}
    (does : ∀ X σ, p.Begins X input good σ → p.block.wp X (fun _ => False) σ) : EndsWell input p.file good := by
  simp only [Program.right, Bool.and_eq_true, decide_eq_true_eq] at right
  obtain ⟨⟨⟨⟨jumps, encoded⟩, pages⟩, small⟩, high⟩ := right
  rintro h launch _ ⟨settings, valid, writes, exits, output, reads, rfl⟩
  unfold Program.file
  generalize is : fileHeader p.size p.text.length p.room ++ p.text ++ assemble p.block.code = file
  have header : (fileHeader p.size p.text.length p.room).length = headerSize := rfl
  have size : file.length = p.size := by rw [← is, List.length_append, List.length_append, header]; rfl
  have parsed : Elf.parse (.ofList file) = some (image (.ofList file) p.text.length p.room) :=
    parse_image (code := p.text ++ assemble p.block.code) (congrArg File.ofList (by rw [← is, List.append_assoc]; rfl)) size.symm small (by unfold Program.size; omega) pages high
  have ok : loadable (.ofList file) launch = true := by rw [loadable, parsed, valid]; rfl
  refine ⟨(startExists _ _ _ _ _ 1#64 (input.getD []) settings ok (by decide) rfl).imp fun _ => And.left, ?_⟩
  rintro ⟨s, _, _⟩ ⟨⟨⟨⟨g, _, _⟩, _, pages', _⟩, l, rfl, wellFormed⟩, world, ⟨⟩⟩
  cases world
  obtain rfl : File.ofList file = g := l.parsed.1.symm
  cases parsed.symm.trans l.parsed.2
  cases l.interpreter.static rfl
  cases l.placed.2 rfl
  have apart := wellFormed.spaceApart rfl
  let X : Setting := ⟨h.config, .alone, pages'.space.footprint, file, p.room, input, good, size ▸ small, high⟩
  have entry : 0 + (base + headerSize + p.text.length) = base + file.length - (assemble p.block.code).length := by
    rw [size, Program.size]; omega
  have begin_ : roomStart = 1073741824 := rfl
  have whole : base + file.length ≤ roomStart := size ▸ small
  have mapped {kind : AccessKind} (use : usable false true kind = true) : PointsTo pages'.space pages'.space.footprint _ kind base file :=
    l.holds (la := base) apart rfl (.head _) rfl use fun k b found => by
      have ⟨within, _⟩ := List.getElem?_eq_some_iff.1 found
      exact ⟨covers_offset within, (code_byte within).trans (by simp [get_ofList, found])⟩
  have empty {kind : AccessKind} (use : usable true false kind = true) : PointsTo pages'.space pages'.space.footprint _ kind roomStart ((List.range p.room).map fun _ => 0#8) :=
    l.holds (la := roomStart) apart rfl (.tail _ (.head _)) rfl use fun k b found => by
      have ⟨within, value⟩ := List.getElem?_eq_some_iff.1 found
      simp only [List.length_map, List.length_range, List.getElem_map] at within value
      exact ⟨covers_offset (g := roomSegment p.room) within, value⟩
  have begins (regs : Table Gpr U64) : p.Begins X input good ⟨regs, fun _ => 0#8, 0, []⟩ := by
    refine ⟨rfl, rfl, rfl, fun room i b found => ?_, ?_, rfl, rfl⟩
    · have ⟨short, _⟩ := List.getElem?_eq_some_iff.1 found
      have inside : base ≤ textStart + i ∧ textStart + i < base + X.file.length := by
        show _ ∧ _ < base + file.length
        rw [size]; unfold Program.size textStart; omega
      rw [Setting.byteAt, ite_eq_left inside, show textStart + i - base = headerSize + i by unfold textStart; omega]
      show file[headerSize + i]? = _
      rw [← is, List.append_assoc, List.getElem?_append_right (by rw [header]; omega), header, Nat.add_sub_cancel_left, List.getElem?_append_left short]
      exact found
    · rw [size] at whole; unfold Program.size at whole; unfold textStart; omega
  refine Halts.total (X := X) ?_ pages'.space.footprint_valid (ProcessImage.alone _ _) ProcessImage.ready l.regs.plain (ProcessImage.plain ⟨writes, exits⟩ output)
  rw [intRegs, l.regs.rip.trans (congrArg _ entry)]
  have goes (regs : Table Gpr U64) := p.block.goes (X := X) (rest := []) jumps (does X _ (begins regs)) fun _ h => h.elim
  simp only [List.append_nil] at goes
  refine goes _ ⟨⟨_, is⟩, encoded⟩ _ _ ⟨apart, mapped rfl, mapped rfl, fun kind use => empty ?_, .start, fun h => ⟨ProcessImage.has (reads h).2 (by decide), (reads h).1, room_kept l rfl (.tail _ (.head _))⟩⟩
  rcases use with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;> rfl

end Executable.Run
