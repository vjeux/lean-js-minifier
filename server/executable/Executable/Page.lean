import Executable.Writes
import Facts.Pages.Compare

/-!
# A page as an executable

`make src` runs a script that prints a page, in the engine of each browser, and gives the bytes of an executable that writes the same. `make_correct` is the theorem about both: what the
script does is said in lean-web's model of JavaScript, and what the executable does in Rattle's model of an x86-64 processor and of Linux.
-/

namespace Executable

open Facts X86 X86.User X86.User.Linux

/-- What an entry of a script's log writes to standard output, if it's a write. -/
def writtenByEntry : Entry → Option (List UInt8)
  | .effect (.write .stdout bytes) => some bytes.data.toList
  | _ => none

/-- What a script has written to standard output, if that is all that it has shown: no error that nobody catches, and nothing else. -/
def written (o : Shown) : Option (List UInt8) := (o.log.mapM writtenByEntry).map List.flatten

/-- In the engine of each browser the script runs to its end, whatever is chosen on the way, writes these bytes to standard output, and shows nothing else. -/
def ScriptWrites (src : Source) (bytes : List UInt8) : Prop :=
  ∀ p ∈ Page.browsers, ∃ v c, (∀ cs, Ecma.Machine.Runs (Page.page p).P (Page.page p).H ((Page.page p).start src) cs (.done v c cs)) ∧
    written (shown ((Page.page p).observe c)) = some bytes

def toByte (b : UInt8) : Byte := b.toBitVec

/-- In every fair run on Linux the file writes these bytes to standard output, does nothing else, and exits with 0. `Ready` says what is taken for granted of Linux and of how the
program is started: standard output is open, and writes to it succeed, if only in part. -/
def FileWrites (file : List Byte) (bytes : List UInt8) : Prop :=
  ∀ h launch world, Demo.Ready h launch world → Correct x86Isa h .any .alone world (.ofList file) launch fun _ => Prints (bytes.map toByte)

/-- What all engines have written, if it's the same. -/
def agreed : List (Option Shown) → Option (List UInt8)
  | [] => none
  | o :: os => match o.bind written with
    | some bytes => if os.all fun o' => o'.bind written == some bytes then some bytes else none
    | none => none

/-- The executable for a script, and what it writes. -/
def make (src : Source) : Option (List Byte × List UInt8) :=
  match agreed (Page.results (budgetFor src) src) with
  | some bytes => if isRight (bytes.map toByte) then some (bytesOf (bytes.map toByte), bytes) else none
  | none => none

theorem agreed_all {bytes : List UInt8} : ∀ {os : List (Option Shown)}, agreed os = some bytes → ∀ o ∈ os, o.bind written = some bytes
  | [], h => by cases h
  | o :: os, h => by
    simp only [agreed] at h
    cases hb : o.bind written with
    | none => rw [hb] at h; cases h
    | some b =>
      rw [hb] at h
      simp only at h
      split at h
      · next all =>
        cases h
        intro o' ho
        rcases List.mem_cons.1 ho with rfl | ho
        · exact hb
        · exact eq_of_beq (List.all_eq_true.1 all o' ho)
      · cases h

/-- spec 080 FR5, FR6: the executable that is made for a script writes the bytes that the script writes, in the engine of each browser. -/
theorem make_correct {src : Source} {file : List Byte} {bytes : List UInt8} (h : make src = some (file, bytes)) : ScriptWrites src bytes ∧ FileWrites file bytes := by
  unfold make at h
  split at h
  · next b hb =>
    split at h
    · next right =>
      cases h
      refine ⟨fun p hp => ?_, fun _ _ _ ready => writes_correct right ready⟩
      have all := agreed_all hb
      rw [Page.results_eq] at all
      have here := all _ (List.mem_map.2 ⟨p, hp, rfl⟩)
      cases hr : Page.result (budgetFor src) src p with
      | none => rw [hr] at here; cases here
      | some o =>
        rw [hr] at here
        obtain ⟨v, c, runs, shows⟩ := ScriptRun.finish_spec (S := Page.page p) hr
        exact ⟨v, c, runs, by rw [shows]; exact here⟩
    · cases h
  · cases h

end Executable
