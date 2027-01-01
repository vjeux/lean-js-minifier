import Executable.Logic

/-!
# The language in which the programs are written

A `Block` is a program with `if` and `while` whose variables are the registers of the processor, and whose data are the bytes of the file and of the room behind it. `Block.code` makes machine code of
it. `Block.wp b Q σ` says what has to be right at the beginning, so that `b` ends and `Q` is right then, whatever Linux chooses. `Block.goes` is the theorem that ties both together, for every program:
the machine code does what `wp` says, on Rattle's model of the processor and of Linux.
-/

namespace Executable

open X86 X86.User X86.User.Linux X86.User.WpEnv X86.Demo

/-- A question about registers. Numbers are without a sign. -/
inductive Test where
  /-- `r` is this number -/
  | is (r : Gpr) (w : U64)
  /-- `r` is less than this number -/
  | below (r : Gpr) (w : U64)
  /-- both are the same -/
  | same (r src : Gpr)
  /-- `r` is less than `src` -/
  | less (r src : Gpr)

def Test.holds (g : Table Gpr U64) : Test → Bool
  | .is r w => decide (g.get r = w)
  | .below r w => decide ((g.get r).toNat < w.toNat)
  | .same r src => decide (g.get r = g.get src)
  | .less r src => decide ((g.get r).toNat < (g.get src).toNat)

def Test.instr : Test → Instr
  | .is r w | .below r w => compareWith r w
  | .same r src | .less r src => WpEnv.compare r src

/-- The jump that is taken when it's so. -/
def Test.yes : Test → Insn.Cond
  | .is .. | .same .. => .equal
  | .below .. | .less .. => .below

/-- The jump that is taken when it isn't. -/
def Test.no : Test → Insn.Cond
  | .is .. | .same .. => .notEqual
  | .below .. | .less .. => .aboveOrEqual

inductive Block where
  | skip
  /-- `r := w` -/
  | put (r : Gpr) (w : U64)
  /-- `r := src` -/
  | copy (r src : Gpr)
  /-- `r := r op src` -/
  | alu (op : Insn.AluOp) (r src : Gpr)
  /-- `r :=` the byte at `from_ + start` -/
  | load (r from_ : Gpr) (start : U64)
  /-- the byte at `to + start := src` -/
  | store (to : Gpr) (start : U64) (src : Gpr)
  /-- Reads at most RDX bytes of standard input to RSI. How many they were is in RAX then. RCX and R11 are lost, and RDI is 0. -/
  | read
  /-- Writes at most RDX bytes from RSI on to standard output. How many they were is in RAX then. RCX and R11 are lost, and RDI is 1. -/
  | write
  | exit (status : U64)
  | seq (a b : Block)
  | cond (t : Test) (yes no : Block)
  | loop (t : Test) (body : Block)

instance : Append Block := ⟨.seq⟩

/-- The jump back to the beginning of a loop, when that jump has `size` bytes. -/
def jumpBack (t : Test) (body : Code) (size : Nat) : Instr := jumpIf t.yes (-(codeSize (body ++ [t.instr]) + .ofNat 64 size))

/-- A jump back that is short has 2 bytes, and 6 otherwise. -/
def backSize (t : Test) (body : Code) : Nat := if (assemble [jumpBack t body 2]).length = 2 then 2 else 6

/-- A jump over nothing is none. -/
def over (code : Code) : Code := if code.isEmpty then [] else [jumpBy (codeSize code)]

def Block.code : Block → Code
  | .skip => []
  | .put r w => [movImm r w]
  | .copy r src => [mov r src]
  | .alu op r src => [Demo.alu op r src]
  | .load r from_ start => [loadByte r from_ start]
  | .store to start src => [storeByte to start src]
  | .read => [movSysno .read, movImm .rdi 0, syscall]
  | .write => [movSysno .write, movImm .rdi 1, syscall]
  | .exit status => Demo.exit status
  | .seq a b => a.code ++ b.code
  | .cond t yes no => [t.instr, jumpIf t.no (codeSize (yes.code ++ over no.code))] ++ (yes.code ++ over no.code) ++ no.code
  | .loop t body => [jumpBy (codeSize body.code)] ++ body.code ++ [t.instr, jumpBack t body.code (backSize t body.code)]

/-- Whether all jumps back are as long as their distances say. Whoever makes an executable asks this. -/
def Block.right : Block → Bool
  | .seq a b | .cond _ a b => a.right && b.right
  | .loop t body => body.right && decide ((assemble [jumpBack t body.code (backSize t body.code)]).length = backSize t body.code)
  | _ => true

/-! ## What a program does -/

variable (X : Setting)

/-- What has to be right, so that the program ends and `Q` is right then. A loop needs something that is right at the beginning of each round, with a number that gets less. -/
def Block.wp : Block → (Now → Prop) → Now → Prop
  | .skip, Q, σ => Q σ
  | .put r w, Q, σ => Q (σ.set r w)
  | .copy r src, Q, σ => Q (σ.set r (σ.regs.get src))
  | .alu op r src, Q, σ => Q (σ.set r (op.apply (σ.regs.get r) (σ.regs.get src)))
  | .load r from_ start, Q, σ => ∃ b, X.byteAt σ.room (σ.regs.get from_ + start).toNat = some b ∧ Q (σ.set r (b.zext 64))
  | .store to start src, Q, σ => ∃ at_, (σ.regs.get to + start).toNat = roomStart + at_ ∧ at_ < X.room ∧ Q { σ with room := fill σ.room at_ [(σ.regs.get src).zext 8] }
  | .read, Q, σ => ∃ input at_, X.input = some input ∧ (σ.regs.get .rsi).toNat = roomStart + at_ ∧ 0 < (σ.regs.get .rdx).toNat ∧ at_ + (σ.regs.get .rdx).toNat ≤ X.room ∧
      ∀ g n bytes, bytes.length ≤ (σ.regs.get .rdx).toNat → n ≤ bytes.length → bytes.take n = (input.drop σ.read).take n → n ≤ (input.drop σ.read).length → (n = 0 → input.drop σ.read = []) →
        g.get .rax = .ofNat 64 n → Goes.Kept (σ.set .rdi 0).regs g → Q { σ with regs := g, read := σ.read + n, room := fill σ.room at_ bytes }
  | .write, Q, σ => ∃ bytes : List Byte, (σ.regs.get .rdx).toNat = bytes.length ∧ bytes ≠ [] ∧ (∀ i b, bytes[i]? = some b → X.byteAt σ.room ((σ.regs.get .rsi).toNat + i) = some b) ∧
      ∀ g n, 0 < n → n ≤ bytes.length → g.get .rax = .ofNat 64 n → Goes.Kept (σ.set .rdi 1).regs g → Q { σ with regs := g, written := σ.written ++ bytes.take n }
  | .exit status, _, σ => ∀ trace, Told X.input.isSome σ.read σ.written trace → X.good trace (.exited (status.slice 0 8))
  | .seq a b, Q, σ => a.wp (b.wp Q) σ
  | .cond t yes no, Q, σ => if t.holds σ.regs then yes.wp Q σ else no.wp Q σ
  | .loop t body, Q, σ => ∃ I : Nat → Now → Prop, (∃ n, I n σ) ∧ ∀ n τ, I n τ → if t.holds τ.regs then body.wp (fun τ' => ∃ m, m < n ∧ I m τ') τ else Q τ

variable {X} {Q Q' : Now → Prop} {σ : Now} {rest : Code}

theorem Block.wp_mono {b : Block} : ∀ {Q Q' : Now → Prop} {σ : Now}, b.wp X Q σ → (∀ τ, Q τ → Q' τ) → b.wp X Q' σ := by
  induction b with
  | skip | put | copy | alu => exact fun h k => k _ h
  | load => exact fun ⟨b, h, q⟩ k => ⟨b, h, k _ q⟩
  | store => exact fun ⟨a, h, i, q⟩ k => ⟨a, h, i, k _ q⟩
  | read => exact fun ⟨input, a, h₁, h₂, h₃, h₄, q⟩ k => ⟨input, a, h₁, h₂, h₃, h₄, fun _ _ _ x₁ x₂ x₃ x₄ x₅ x₆ x₇ => k _ (q _ _ _ x₁ x₂ x₃ x₄ x₅ x₆ x₇)⟩
  | write => exact fun ⟨bytes, h₁, h₂, h₃, q⟩ k => ⟨bytes, h₁, h₂, h₃, fun _ _ x₁ x₂ x₃ x₄ => k _ (q _ _ x₁ x₂ x₃ x₄)⟩
  | exit => exact fun h _ => h
  | seq a b iha ihb => exact fun h k => iha h fun _ h => ihb h k
  | cond t yes no ihy ihn =>
    intro Q Q' σ h k
    unfold Block.wp at h ⊢
    split at h
    · next yes => rw [ite_eq_left yes]; exact ihy h k
    · next no => rw [ite_eq_right no]; exact ihn h k
  | loop t body ih =>
    rintro Q Q' σ ⟨I, start, round⟩ k
    refine ⟨I, start, fun n τ h => ?_⟩
    have := round n τ h
    split at this
    · next yes => rw [ite_eq_left yes]; exact this
    · next no => rw [ite_eq_right no]; exact k _ this

/-! ## The machine code does it -/

theorem Test.yes_tests (t : Test) {a : IntRegs} (s : WpEnv) (x) (P : IntRegs → Contents → Prop) {g : Table Gpr U64} (e : a.gpr = g)
    (k : ∀ f, t.yes.holds f = t.holds g → P { a with flags := f } x.mem) : s.Computes t.instr a x P := by
  subst e
  cases t with
  | is r w => exact .compareWith fun f zf _ => k f (by simp only [Test.yes, Test.holds, Insn.Cond.holds]; exact Bool.eq_iff_iff.2 (by simp [zf]))
  | below r w => exact .compareWith fun f _ cf => k f (by simp only [Test.yes, Test.holds, Insn.Cond.holds]; exact Bool.eq_iff_iff.2 (by simp [cf]))
  | same r src => exact .compare fun f zf _ => k f (by simp only [Test.yes, Test.holds, Insn.Cond.holds]; exact Bool.eq_iff_iff.2 (by simp [zf]))
  | less r src => exact .compare fun f _ cf => k f (by simp only [Test.yes, Test.holds, Insn.Cond.holds]; exact Bool.eq_iff_iff.2 (by simp [cf]))

theorem Test.no_yes (t : Test) (f : Flags) : t.no.holds f = !t.yes.holds f := by cases t <;> rfl

theorem goes_over {code : Code} (k : Goes X rest σ) : Goes X (over code ++ (code ++ rest)) σ := by
  unfold over
  split
  · next none => rw [List.isEmpty_iff.1 none]; exact k
  · exact fun here => Goes.jump (rest := code ++ rest) (Setting.EndsWith.after (body := code) here.tail) (Goes.address_add (body := code) here.tail) k here

theorem Block.goes : ∀ (b : Block), b.right = true → ∀ {Q : Now → Prop} {σ : Now} {rest : Code}, b.wp X Q σ → (∀ τ, Q τ → Goes X rest τ) → Goes X (b.code ++ rest) σ := by
  intro b
  induction b with
  | skip => exact fun _ _ _ _ h k => k _ h
  | put r w => exact fun _ _ _ _ h k => .sets .movImm (k _ h)
  | copy r src => exact fun _ _ _ _ h k => .sets .mov (k _ h)
  | alu op r src => exact fun _ _ _ _ h k => .sets (.alu op) (k _ h)
  | load r from_ start => exact fun _ _ _ _ ⟨_, is, h⟩ k => .load is (k _ h)
  | store to start src => exact fun _ _ _ _ ⟨_, is, inside, h⟩ k => .store is inside (k _ h)
  | read =>
    exact fun _ _ _ _ ⟨_, _, is, rsi, more, inside, h⟩ k => .sets .movImm (.sets .movImm (.read is rfl rfl rsi more inside fun _ _ _ x₁ x₂ x₃ x₄ x₅ x₆ x₇ => k _ (h _ _ _ x₁ x₂ x₃ x₄ x₅ x₆
      fun q hq => (x₇ q hq).trans (by
        have : q ≠ .rax := by rintro rfl; cases hq
        simp [Now.set, Table.get_set, this]))))
  | write =>
    exact fun _ _ _ _ ⟨_, rdx, more, there, h⟩ k => .sets .movImm (.sets .movImm (.write rfl rfl rdx more there fun _ _ x₁ x₂ x₃ x₄ => k _ (h _ _ x₁ x₂ x₃
      fun q hq => (x₄ q hq).trans (by
        have : q ≠ .rax := by rintro rfl; cases hq
        simp [Now.set, Table.get_set, this]))))
  | exit status => exact fun _ _ _ _ h _ => .exit h
  | seq a b iha ihb =>
    intro right Q σ rest h k
    have ⟨ra, rb⟩ := Bool.and_eq_true_iff.1 right
    rw [Block.code, List.append_assoc]
    exact iha ra h fun _ h => ihb rb h k
  | cond t yes no ihy ihn =>
    intro right Q σ rest h k
    have ⟨ry, rn⟩ := Bool.and_eq_true_iff.1 right
    rw [Block.code, List.append_assoc, List.append_assoc]
    intro here
    have there := here.tail.tail
    refine Goes.jumpsIf (taken := !t.holds σ.regs) (target := no.code ++ rest) (fun s a x P e k => t.yes_tests s x P e fun f is => k f (by rw [t.no_yes, is])) (Setting.EndsWith.after (body := yes.code ++ over no.code) there)
      (Goes.address_add (body := yes.code ++ over no.code) there) (fun no' => ?_) (fun yes' => ?_) here
    · unfold Block.wp at h
      rw [ite_eq_right (by simpa using no')] at h
      exact ihn rn h k
    · unfold Block.wp at h
      rw [ite_eq_left (by simpa using yes')] at h
      rw [List.append_assoc]
      exact ihy ry h fun τ hτ => goes_over (k τ hτ)
  | loop t body ih =>
    intro right Q σ rest ⟨I, ⟨n, start⟩, round⟩ k
    have ⟨rb, size⟩ := Bool.and_eq_true_iff.1 right
    have size := of_decide_eq_true size
    rw [Block.code, List.append_assoc, List.append_assoc]
    intro here
    have inside := here.tail
    have split : body.code ++ ([t.instr, jumpBack t body.code (backSize t body.code)] ++ rest) = (body.code ++ [t.instr, jumpBack t body.code (backSize t body.code)]) ++ rest := (List.append_assoc ..).symm
    have back : X.address (body.code ++ ([t.instr, jumpBack t body.code (backSize t body.code)] ++ rest)) =
        X.address rest + -(codeSize (body.code ++ [t.instr]) + .ofNat 64 (backSize t body.code)) := by
      have whole := Goes.address_add (X := X) (body := body.code ++ [t.instr, jumpBack t body.code (backSize t body.code)]) (rest := rest) (split ▸ inside)
      have sizes : codeSize (body.code ++ [t.instr, jumpBack t body.code (backSize t body.code)]) = codeSize (body.code ++ [t.instr]) + .ofNat 64 (backSize t body.code) := by
        rw [codeSize, show body.code ++ [t.instr, jumpBack t body.code (backSize t body.code)] = (body.code ++ [t.instr]) ++ [jumpBack t body.code (backSize t body.code)] by simp, assemble_append,
          List.length_append, size]
        exact BitVec.ofNat_add ..
      rw [split, whole, sizes, ← BitVec.sub_eq_add_neg, BitVec.add_sub_cancel]
    have turns : ∀ n τ, I n τ → Goes X ([t.instr, jumpBack t body.code (backSize t body.code)] ++ rest) τ := by
      intro n
      induction n using Nat.strongRecOn with | ind n again => ?_
      intro τ h
      have := round n τ h
      refine Goes.jumpsIf (taken := t.holds τ.regs) (fun s a x P e k => t.yes_tests s x P e fun f is => k f is) inside back (fun yes => ?_) (fun no => ?_)
      · rw [ite_eq_left yes] at this
        exact ih rb this fun τ' ⟨m, less, h⟩ => again m less τ' h
      · rw [ite_eq_right (by simp [no])] at this
        exact k _ this
    exact Goes.jump (rest := body.code ++ _) (Setting.EndsWith.after (body := body.code) inside) (Goes.address_add (body := body.code) inside) (turns n σ start) here

end Executable
