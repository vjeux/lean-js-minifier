import Lean.Elab.Command
import Facts.Bytes
import Facts.Contexts
import Facts.Garbage
import Facts.Numbers
import Facts.Objects
import Facts.Patterns
import Facts.Strings

/-!
# The primitives that carry over

For which of lean-web's primitives it is proved that they do with other addresses what they did (`Carries`), or that they do so when a check says yes (`CarriesIf`). The
table is made from the theorems of `Facts.Prims`, and each entry has its proof in it, so a primitive without one can't be listed. What isn't listed is refused (spec 020 FR8).
-/

namespace Facts

open Ecma Ecma.Machine

/-- What has to be checked before a primitive runs, and the proof that it carries over then. -/
structure Carried (M : Model) (p : Env M → List (Value M) → M.Store → Res M (Value M)) where
  check : Check M
  proof : CarriesIf check p

open Lean Meta Elab Command in
/-- Defines `carries?`: for each primitive whose function has a theorem in `Facts.Prims`, that theorem. -/
elab "carries_table" : command => do
  let .inductInfo info ← getConstInfo ``Ecma.Notation.Prim | throwError "not an inductive type"
  let mut arms : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  for c in info.ctors do
    let function ← liftTermElabM <| withLocalDeclD `M (mkConst ``Ecma.Model) fun M => do
      let e ← mkAppOptM ``Ecma.Machine.Prim.run #[M, mkConst c]
      let some e ← unfoldDefinition? e | return none
      return (← whnfCore e).getAppFn.constName?
    let some function := function | continue
    let proof := `Facts.Prims ++ function.componentsRev.head!
    let some known := (← getEnv).find? proof | continue
    let states (what : Lean.Name) : Bool := (known.type.find? (·.isConstOf what)).isSome
    let term ← if states ``Follows then `(Carries.always (Follows.carries $(mkIdent proof)))
      else if states ``Carries then `(Carries.always $(mkIdent proof))
      else `($(mkIdent proof))
    arms := arms.push (← `(Lean.Parser.Term.matchAltExpr| | $(mkIdent c) => some ⟨_, $term⟩))
  arms := arms.push (← `(Lean.Parser.Term.matchAltExpr| | _ => none))
  let name := mkIdent `carries?
  elabCommand (← `(/-- The proof for a primitive, if there is one. -/
    def $name (M : Model) : (p : Ecma.Notation.Prim) → Option (Carried M (Prim.run p)) $arms:matchAlt*))

carries_table

variable {M : Model}

/-- Whether a primitive can run with these arguments: it has a proof, and what that asks for is so. -/
def Knowledge.canRun (K : Knowledge M.toSorts) (p : Notation.Prim) (E : Env M) (args : List (Value M)) (σ : M.Store) : Bool :=
  match carries? M p with
  | some c => c.check K E args σ
  | none => false

theorem carries_of {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} {p : Notation.Prim} {E : Env M} {σ τ : M.Store} {args : List (Value M)}
    (hp : K.canRun p E args σ = true) (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (hc : K.clears args = true) :
    Alike F R F.val (Prim.run p E args σ) (Prim.run p (F.env E) (args.map F.val) τ) := by
  unfold Knowledge.canRun at hp
  split at hp
  · next c _ => exact c.proof h hF hR args hc hp
  · cases hp

end Facts
