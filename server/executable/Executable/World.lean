import Executable.Read

/-!
# The world around a program

`World.talks input` is what a program can count on. A write to standard output takes some bytes, at least one. When there is an `input`, a read from standard input gives its next bytes, as many as
Linux likes, and none only at its end. Nobody sends a signal. Nothing is said of any other call.
-/

namespace Executable

open X86 X86.User X86.User.Linux

/-- How many bytes of standard input a reply says it gave. -/
def given : Event interface → Nat
  | .reply _ (.syscall .read (.value file :: _) _) a => if file == 0#64 && !isErrno a.result then a.result.toNat else 0
  | _ => 0

/-- How many bytes of standard input have been given. -/
def readBy (trace : List (Event interface)) : Nat := (trace.map given).sum

/-- A call that reads from standard input, for at least one byte. -/
def reads : Request → Bool := transfers [.read] 0#64

/-- A call that writes at least one byte to standard output. -/
def writes : Request → Bool := transfers writeCalls 1#64

/-- A reply to a read when `left` is left of the input: the next bytes of it, and none only if there are none. Behind them the buffer can have anything. -/
structure Gives (left : List Byte) (a : SyscallReply) : Prop where
  fine : isErrno a.result = false
  quiet : a.signal = none
  next : (a.outputs.headD []).take a.result.toNat = left.take a.result.toNat
  most : a.result.toNat ≤ left.length
  least : a.result = 0#64 → left = []

/-- What is asked of a reply while `left` is left of the input. -/
def Fair (left : List Byte) : Event interface → Prop
  | .reply _ (.syscall call args cut) a =>
    (reads (.syscall call args cut) = true → Gives left a) ∧
      (writes (.syscall call args cut) = true → movedNothing (.reply 0 (.syscall call args cut) a) = false ∧ a.signal = none)
  | _ => True

/-- The state of this world is what is left of the input. Without an input, nothing is said of reads. -/
def _root_.X86.User.World.talks (input : Option (List Byte)) : World interface (List Byte) :=
  .ofReplies (input.getD []) (fun left i q a after => Fair left (.reply i q a) ∧ after = left.drop (given (.reply i q a))) fun q => (input.isSome && reads q) || writes q

theorem readBy_add {trace : List (Event interface)} {e : Event interface} : readBy (trace ++ [e]) = readBy trace + given e := by
  simp [readBy]

/-- The trace says what is left. -/
theorem left_of_trace {input : Option (List Byte)} {left : List Byte} {trace : List (Event interface)} (h : (World.talks input).Reachable trace left) :
    left = (input.getD []).drop (readBy trace) := by
  obtain ⟨_, _, rfl, path⟩ := h
  induction path with
  | start => simp [readBy]
  | event before step ih =>
    rw [readBy_add]
    cases step with
    | request => exact ih
    | notice => exact ih
    | reply replies => rw [replies.2, ih, List.drop_drop]
    | sample samples => cases samples; exact ih
    | act moves => exact moves.elim
  | silent before step ih => cases step with | internal moves => exact moves.elim

/-- A read from standard input, when there is one, or a write to standard output. -/
def talk (asks : Bool) (e : Event interface) : Bool := (asks && isTransfer [.read] 0#64 e) || isTransfer writeCalls 1#64 e

/-- What has happened: nothing but writes to standard output and, when the program `asks`, reads from standard input. `read` bytes of the input are read, and `written` is written. -/
structure Told (asks : Bool) (read : Nat) (written : List Byte) (trace : List (Event interface)) : Prop where
  only : trace.all (talk asks) = true
  read : readBy trace = read
  written : output 1#64 trace = written

theorem Told.start {asks : Bool} : Told asks 0 [] [] := ⟨rfl, rfl, rfl⟩

/-- Without an input it's what Rattle's model calls `Prints`. -/
theorem Told.prints {text : List Byte} {trace : List (Event interface)} (h : Told false 0 text trace) : Prints text trace (.exited 0#8) := ⟨h.only, h.written, rfl⟩

end Executable
