import Ecma.Machine.Run

/-!
# Steps without a choice

The machine goes from one configuration to another and asks for nothing on the way.
-/

namespace Facts

open Ecma Ecma.Machine

/-- The run comes from one configuration to another without a choice. -/
inductive Comes {M : Model} (P : Machine.Program) (H : HostOps M) : Config M H → Config M H → Prop where
  | here {c} : Comes P H c c
  | next {c c' w} (h : step P H c = .next c') (hr : Comes P H c' w) : Comes P H c w

theorem Comes.trans {M : Model} {P : Machine.Program} {H : HostOps M} {a b c : Config M H} (h : Comes P H a b) (h' : Comes P H b c) : Comes P H a c := by
  induction h with
  | here => exact h'
  | next hs _ ih => exact .next hs (ih h')

theorem Comes.runs {M : Model} {P : Machine.Program} {H : HostOps M} {c w : Config M H} (h : Comes P H c w) {cs : List H.Choice} {r : RunResult M H}
    (hr : Runs P H w cs r) : Runs P H c cs r := by
  induction h with
  | here => exact hr
  | next hs _ ih => exact .next (Step_of_next hs) (ih hr)

end Facts
