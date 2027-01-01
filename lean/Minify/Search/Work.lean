import Facts.Source
import Facts.Pages.Behavior

/-!
# How much work a script does

A shorter script can be slower: a function in the place of three assignments is called three times for each click, and a cache costs some letters. So the output may take
at most an eighth more steps of the machine than the given script, until the page ends or waits for the first time, and after each event (spec 040 FR6).

Nothing here is proved, and no theorem needs it.
-/

namespace Minify.Search

open Ecma Ecma.Machine
open Facts (Source ScriptRun)

/-- How much work the output may do: so many eighths of the steps that the given script takes, or any number of them. -/
structure Work where
  eighths : Option Nat := some 9

/-- Goes on until the page waits or ends. Gives how many steps that took, and what can happen then. `none` when it takes more than `most`, or gets stuck. -/
partial def restOf {M : Model} {H : HostOps M} (P : Program) (most : Nat) (c : Config M H) (n : Nat := 0) : Option (Nat × Option (H.Choice → Option (Config M H))) :=
  if n > most then none else
  match step P H c with
  | .next c => restOf P most c (n + 1)
  | .needs _ next => some (n, some next)
  | .done .. => some (n, none)
  | .stop .. => none

/-- The steps that a script takes until the page ends or waits, and then after each of so many events. -/
def stepsOf {M : Model} (S : ScriptRun M) (budget : Nat) (event : Nat → S.H.Choice) (events : Nat) (src : Source) : List Nat := Id.run do
  let some (n, next) := restOf S.P budget (S.start src) | return []
  let mut all := [n]
  let mut next := next
  for i in [0:events] do
    let some after := next | break
    let some c := after (event i) | break
    let some (n, more) := restOf S.P budget c | break
    all := n :: all
    next := more
  return all.reverse

namespace Work
variable (w : Work)

/-- Counts beside what else is done, where there is a limit. -/
def count (steps : Source → List Nat) (src : Source) : Task (List Nat) := match w.eighths with
  | none => .pure []
  | some _ => .spawn fun _ => steps src

/-- Whether a script does no more than it may, next to the given one: `theirs` are the steps of that. -/
def allows (theirs ours : Task (List Nat)) : Bool := match w.eighths with
  | none => true
  | some n => !theirs.get.isEmpty && ours.get.length == theirs.get.length && (theirs.get.zip ours.get).all fun (a, b) => b * 8 ≤ a * n

end Work

end Minify.Search
