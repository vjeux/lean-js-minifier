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

Each of lean-web's primitives does with other addresses what it did (`Carries`), or does so when a check says yes (`CarriesIf`). The table is made from the theorems of
`Facts.Prims`, and it has to have all primitives: a new one of lean-web stops the build until it has its theorem (spec 020 FR8).
-/

namespace Facts

open Ecma Ecma.Machine

/-- What has to be checked before a primitive runs, and the proof that it carries over then. -/
structure Carried (M : Model) (p : Env M → List (Value M) → M.Store → Res M (Value M)) where
  check : Check M
  proof : CarriesIf check p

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
    let term ← if states ``Follows then `(Carries.always (Follows.carries $(mkIdent proof)))
      else if states ``Carries then `(Carries.always $(mkIdent proof))
      else `($(mkIdent proof))
    arms := arms.push (← `(Lean.Parser.Term.matchAltExpr| | $(mkIdent c) => ⟨_, $term⟩))
  let name := mkIdent `carried
  elabCommand (← `(/-- The proof for a primitive, with its check. -/
    def $name (M : Model) : (p : Ecma.Notation.Prim) → Carried M (Prim.run p) $arms:matchAlt*))

carried_table

variable {M : Model}

/-- Whether a primitive can run with these arguments: whether what it looks at besides them has no unknown in it that matters. -/
def Knowledge.canRun (K : Knowledge M.toSorts) (p : Notation.Prim) (E : Env M) (args : List (Value M)) (σ : M.Store) : Bool := (carried M p).check K E args σ

theorem carries_of {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} {p : Notation.Prim} {E : Env M} {σ τ : M.Store} {args : List (Value M)}
    (hp : K.canRun p E args σ = true) (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (hc : K.clears args = true) :
    Alike F R F.val (Prim.run p E args σ) (Prim.run p (F.env E) (args.map F.val) τ) := (carried M p).proof h hF hR args hc hp

/-! ## Where nothing is unknown -/

theorem nothing_tells (byValue : Bool) (v w : Value M) : (Knowledge.nothing : Knowledge M.toSorts).tells byValue v w = true := by
  cases byValue <;> simp only [Knowledge.tells, Knowledge.same, clear_none, Bool.and_self, Option.isSome_some]

theorem nothing_clearRefs (rs : List Ref) : (Knowledge.nothing : Knowledge M.toSorts).clearRefs rs = true := Knowledge.clearRefs_iff.2 fun _ _ => rfl

theorem nothing_searchesClear (home : Name) (σ : M.Store) : ∀ (n : Nat) (todo : List Ref) (G : Garbage.Found M),
    (Knowledge.nothing : Knowledge M.toSorts).searchesClear home σ n todo G = true
  | n, [], _ => by cases n <;> rfl
  | 0, _ :: _, _ => rfl
  | n + 1, r :: todo, ⟨m, hs⟩ => by
    simp only [Knowledge.searchesClear, Knowledge.holdsClear, nothing_clearRefs, Bool.and_self]
    split
    · exact nothing_searchesClear home σ n _ _
    · split <;> exact nothing_searchesClear home σ n _ _

/-- spec 020 FR2: no check says no to a run without unknowns. -/
theorem nothing_canRun (p : Notation.Prim) (E : Env M) (args : List (Value M)) (σ : M.Store) : (Knowledge.nothing : Knowledge M.toSorts).canRun p E args σ = true := by
  have elements : tellsElements Knowledge.nothing E args σ = true := by
    unfold tellsElements
    split
    · exact List.all_eq_true.2 fun _ _ => nothing_tells _ _ _
    · rfl
  cases p <;> try rfl
  case indexOf => exact elements
  case occurrences => exact elements
  case approximate =>
    exact List.all_eq_true.2 fun v _ => by split <;> first | exact clears_none _ | rfl
  case tableValue =>
    show tellsKeys Knowledge.nothing E args σ = true
    unfold tellsKeys
    split
    · split
      · exact List.all_eq_true.2 fun _ _ => by split <;> first | exact nothing_tells _ _ _ | rfl
      · rfl
    · rfl
  case ownSymbolKeys =>
    show hasClearKeys Knowledge.nothing E args σ = true
    unfold hasClearKeys
    split <;> first | exact clears_none _ | rfl
  case newSymbol =>
    show makesSymbol Knowledge.nothing E args σ = true
    unfold makesSymbol
    split <;> rfl
  case nativeFunctionSource =>
    show hasClearName Knowledge.nothing E args σ = true
    unfold hasClearName
    split <;> first | exact clear_none _ | rfl
  case garbage =>
    show reachesClear Knowledge.nothing E args σ = true
    unfold reachesClear
    split
    · split
      · simp only [nothing_clearRefs, nothing_searchesClear, Bool.and_self]
      · rfl
    · rfl

end Facts
