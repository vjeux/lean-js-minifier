import Executable.Steps

/-!
# A file that writes a text which is known when it's made

The text is in the file, and 69 bytes of code write it. `fixed_correct` says so, for every text.
-/

namespace Executable

open X86 X86.User X86.User.Linux X86.Demo Gpr

def fixed (text : List Byte) : Program where
  text := text
  pages := 1
  block := .put rbx (.ofNat 64 textStart) ++ .put Gpr.r14 (.ofNat 64 (textStart + text.length)) ++ send

/-- spec 080 FR6: in every fair run the file writes the text to standard output, does nothing else, and ends with 0. -/
theorem fixed_correct {text : List Byte} (right : (fixed text).right = true) : EndsWell none (fixed text).file (Prints text) := by
  refine Program.correct right fun X σ b => ?_
  have high := X.short
  have short : textStart + text.length ≤ roomStart := b.short
  have start : roomStart = 1073741824 := rfl
  refine send_wp (σ := (σ.set rbx _).set Gpr.r14 _) (start := textStart) (out := text) rfl rfl (by omega) (b.text _) b.written fun trace told => ?_
  rw [b.good_]
  have told : Told X.input.isSome σ.read text trace := told
  rw [b.input_, b.read] at told
  exact told.prints

end Executable
