import Lean.Elab.Command
import Minify.Unknown.Pure

/-!
# The primitives that carry over

For which of lean-web's primitives it is proved that they do with other addresses what they did (`Carries`). The table is made from the theorems of
`Minify.Prims`, and each entry has its proof in it, so a primitive without one can't be listed. What isn't listed is refused (spec 020 FR8).
-/

namespace Minify

open Ecma Ecma.Machine

open Lean Meta Elab Command in
/-- Defines `carries?`: for each primitive whose function has a theorem in `Minify.Prims`, that theorem. -/
elab "carries_table" : command => do
  let .inductInfo info ← getConstInfo ``Ecma.Notation.Prim | throwError "not an inductive type"
  let mut arms : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  for c in info.ctors do
    let function ← liftTermElabM <| withLocalDeclD `M (mkConst ``Ecma.Model) fun M => do
      let e ← mkAppOptM ``Ecma.Machine.Prim.run #[M, mkConst c]
      let some e ← unfoldDefinition? e | return none
      return (← whnfCore e).getAppFn.constName?
    let some function := function | continue
    let proof := `Minify.Prims ++ function.componentsRev.head!
    let some known := (← getEnv).find? proof | continue
    let term ← if (known.type.find? (·.isConstOf ``Follows)).isSome then `(Follows.carries $(mkIdent proof)) else `($(mkIdent proof))
    arms := arms.push (← `(Lean.Parser.Term.matchAltExpr| | $(mkIdent c) => some ⟨$term⟩))
  arms := arms.push (← `(Lean.Parser.Term.matchAltExpr| | _ => none))
  let name := mkIdent `carries?
  elabCommand (← `(/-- The proof for a primitive, if there is one. -/
    def $name (M : Model) : (p : Ecma.Notation.Prim) → Option (PLift (Carries (M := M) (Prim.run p))) $arms:matchAlt*))

carries_table

theorem carries_of {M : Model} {p : Notation.Prim} (h : (carries? M p).isSome = true) : Carries (M := M) (Prim.run p) :=
  ((carries? M p).get h).down

end Minify
