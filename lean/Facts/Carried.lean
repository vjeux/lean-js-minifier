import Lean.Elab.Command
import Facts.Bytes
import Facts.Contexts
import Facts.Garbage
import Facts.Numbers
import Facts.Objects
import Facts.Patterns
import Facts.Strings

/-!
# The primitives carry over

What stands for each of lean-web's primitives in a run with unknowns: mostly the primitive itself, when no unknown is in its arguments (`Carries`), or when a check says yes, too
(`CarriesIf`). The table is made from the theorems of `Facts.Prims`, and it has to have all primitives: a new one of lean-web stops the build until it has its theorem
(spec 020 FR8).
-/

namespace Facts

open Ecma Ecma.Machine

/-- What stands for a primitive in a run with unknowns, and the proof that it can. -/
structure Carried (M : Model) (p : Env M → List (Value M) → M.Store → Res M (Value M)) where
  run : Stand M
  proof : StandsFor run p

open Lean Meta Elab Command in
/-- Defines `carried`: for each primitive the theorem in `Facts.Prims` with the name of its function. -/
elab "carried_table" : command => do
  let .inductInfo info ← getConstInfo ``Ecma.Notation.Prim | throwError "not an inductive type"
  let mut arms : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  for c in info.ctors do
    let function ← liftTermElabM <| withLocalDeclD `M (mkConst ``Ecma.Model) fun M => do
      let e ← mkAppOptM ``Ecma.Machine.Prim.run #[M, mkConst c]
      let some e ← unfoldDefinition? e | return none
      return (← whnfCore e).getAppFn.constName?
    let some function := function | throwError "{c} has no function"
    let proof := `Facts.Prims ++ function.componentsRev.head!
    let some known := (← getEnv).find? proof | throwError "{c} has no theorem: {proof}"
    let states (what : Lean.Name) : Bool := (known.type.find? (·.isConstOf what)).isSome
    let term ← if states ``StandsFor then `($(mkIdent proof))
      else if states ``CarriesIf then `(CarriesIf.stands $(mkIdent proof))
      else if states ``Carries then `(CarriesIf.stands (Carries.always $(mkIdent proof)))
      else `(CarriesIf.stands (Carries.always (Follows.carries $(mkIdent proof))))
    arms := arms.push (← `(Lean.Parser.Term.matchAltExpr| | $(mkIdent c) => ⟨_, $term⟩))
  let name := mkIdent `carried
  elabCommand (← `(/-- What stands for each primitive in a run with unknowns. -/
    def $name (M : Model) : (p : Ecma.Notation.Prim) → Carried M (Prim.run p) $arms:matchAlt*))

carried_table

/-! ## Where nothing is unknown -/

variable {M : Model} {E : Env M} {σ : M.Store}

theorem itself_nothing {check : Check M} {p : Env M → List (Value M) → M.Store → Res M (Value M)} {args : List (Value M)} (hc : check Knowledge.nothing E args σ = true) :
    itself check p Knowledge.nothing E args σ = p E args σ := by
  unfold itself; rw [clears_none, hc]; rfl

theorem sameIn_nothing (byValue : Bool) (v w : Value M) : (Knowledge.nothing : Knowledge M.toSorts).sameIn byValue v w = some (sameIn byValue v w) := by
  simp only [Knowledge.sameIn, clear_none, Bool.and_self]

theorem amongIn_nothing (byValue : Bool) (v : Value M) : ∀ ws : List (Value M), ((Knowledge.nothing : Knowledge M.toSorts).amongIn byValue v ws).isSome = true
  | [] => rfl
  | w :: ws => by
    simp only [Knowledge.amongIn, sameIn_nothing]
    cases sameIn byValue v w with
    | true => rfl
    | false => exact amongIn_nothing byValue v ws

theorem knowsRows_nothing (byValue : Bool) (v : Value M) : ∀ rows : List (Notation.Lit × Notation.Lit),
    (Knowledge.nothing : Knowledge M.toSorts).knowsRows E σ byValue v rows = true
  | [] => rfl
  | (l, _) :: rows => by
    unfold Knowledge.knowsRows
    cases Prim.literal E σ l with
    | error => rfl
    | ok w =>
      simp only [sameIn_nothing]
      cases sameIn byValue v w with
      | true => rfl
      | false => exact knowsRows_nothing byValue v rows

/-- spec 020 FR2: no check says no to a run without unknowns: there each primitive stands for itself. (In the place of `garbage` is the same search, with nothing to leave
out.) -/
theorem carried_nothing (p : Notation.Prim) (hp : p ≠ .garbage) (args : List (Value M)) : (carried M p).run Knowledge.nothing E args σ = Prim.run p E args σ := by
  cases p <;> try exact itself_nothing (check := fun _ _ _ _ => true) rfl
  case garbage => exact absurd rfl hp
  case approximate => exact itself_nothing (List.all_eq_true.2 fun v _ => by split <;> first | exact clears_none _ | rfl)
  case indexOf =>
    refine itself_nothing ?_
    unfold tellsFirst
    split <;> first | exact amongIn_nothing _ _ _ | rfl
  case occurrences =>
    refine itself_nothing ?_
    unfold tellsElements
    split
    · exact List.all_eq_true.2 fun _ _ => by rw [sameIn_nothing]; rfl
    · rfl
  case tableValue =>
    refine itself_nothing ?_
    unfold tellsKeys
    split
    · split <;> first | exact knowsRows_nothing _ _ _ | rfl
    · rfl
  case ownSymbolKeys =>
    refine itself_nothing ?_
    unfold hasClearKeys
    split <;> first | exact clears_none _ | rfl
  case newSymbol =>
    refine itself_nothing ?_
    unfold makesSymbol
    split <;> rfl
  case nativeFunctionSource =>
    refine itself_nothing ?_
    unfold hasClearName
    split <;> first | exact clear_none _ | rfl

end Facts
