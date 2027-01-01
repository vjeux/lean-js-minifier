import Ecma.Meta.Decide
import Facts.Steps
import Minify.Run.Click

/-!
# The page with a button has the steps of the standard

lean-web's theorems about the steps for numbers, and those of `Facts`, speak of any program that has them as ES2026 has them (`HasSteps`). Lowering goes by the names of the algorithms
alone, and the page brings algorithms of its own and leaves some of the standard's to the visitor. So here the kernel looks at the program that the page runs, as it is linked and
lowered: if it had another one of these algorithms, this would not build (lean-web-facts spec 025 FR5).
-/

namespace Minify.Click

open Ecma EcmaEngine EcmaEngine.KernelTest
open EcmaEngine.ShortcutCorrect (HasNames operations alternatives rulesAt)
open EcmaEngine.ShortcutCorrect.Keys (HasKeys decimals)
open EcmaEngine.ShortcutCorrect.Numbers (HasNumbers)
open Facts (HasSteps alsoRead)

/-- What `HasSteps` asks of a program: the definitions of the algorithms, the rules for names and for numbers in decimal digits, and the early errors of the latter. -/
def partsOf (P : Machine.Program) : List (Option Machine.Def) × List (List (Option (Option (List Machine.Rule) × Option Machine.Rule))) × List (Option (List Machine.Rule)) :=
  ((calculating ++ keying ++ pointing ++ naming ++ alsoRead).map P.def?, operations.map fun op => alternatives.map (rulesAt P op), decimals.map (P.earlyErrors.find? ·))

/-- ES2026 has no early errors for a number in decimal digits. -/
theorem no_early_errors : (partsOf Es2026).2.2 = decimals.map fun _ => none := by decide +kernel

theorem has_steps_of {P : Machine.Program} (h : partsOf P = partsOf Es2026) : HasSteps P.plain := by
  have steps := List.map_inj_left.1 (show (calculating ++ keying ++ pointing ++ naming ++ alsoRead).map P.def? = (calculating ++ keying ++ pointing ++ naming ++ alsoRead).map Es2026.def? from
    congrArg Prod.fst h)
  have rules := List.map_inj_left.1 (show operations.map (fun op => alternatives.map (rulesAt P op)) = operations.map (fun op => alternatives.map (rulesAt Es2026 op)) from congrArg (·.2.1) h)
  have early := List.map_inj_left.1 (show decimals.map (P.earlyErrors.find? ·) = decimals.map fun _ => none from (congrArg (·.2.2) h).trans no_early_errors)
  have plain {a : AlgId} (ha : a ∈ calculating ++ keying ++ pointing ++ naming ++ alsoRead) : P.plain.def? a = (Es2026.def? a).map Machine.Def.plain := by
    rw [ShortcutCorrect.def?_plain, steps a ha]
  simp only [List.mem_append, or_assoc] at plain
  have names : HasNames P.plain := ⟨fun a ha => plain (.inr (.inr (.inr (.inl ha)))), fun op ho alt ha => List.map_inj_left.1 (rules op ho) alt ha⟩
  exact ⟨⟨fun a ha => plain (.inl ha), fun a ha => plain (.inr (.inl ha)), names, fun a ha => plain (.inr (.inr (.inl ha))), early⟩, fun a ha => plain (.inr (.inr (.inr (.inr ha))))⟩

/-- The parts of the page's program, if it can be linked, whatever parses its scripts. -/
def linkedParts (es : Notation.Program) (parser : ParserOps) :=
  (Run.Test262.withHost (BuiltIns.asFarAsKnown (es.leave Page.ofTheVisitor)) parser host).toOption.map partsOf

theorem linked (parser : ParserOps) : linkedParts Ecma.Gen.Es2026.AnnexB.program parser = some (partsOf Es2026) := by kernel_computes

/-- The same where the engine has more time zones than UTC. -/
theorem linked_with_zones (parser : ParserOps) : linkedParts (Intl.Zones.withZones Ecma.Gen.Es2026.AnnexB.program) parser = some (partsOf Es2026) := by kernel_computes

/-- lean-web-facts spec 025 FR5: in every engine the page has the steps of ES2026 that the summaries speak of. -/
theorem has_steps (p : EcmaEngine.Profile) : HasSteps (program p).plain := by
  have parts : linkedParts (Run.Test262.inZones p.timeZones Ecma.Gen.Es2026.AnnexB.program) EcmaParse.Es2026.AnnexB.edition.ops = some (partsOf Es2026) := by
    cases p.timeZones with
    | utc => exact linked _
    | _ => exact linked_with_zones _
  unfold linkedParts at parts
  unfold program
  dsimp only
  split
  · next P hp => rw [hp] at parts; exact has_steps_of (Option.some.inj parts)
  · next hp => rw [hp] at parts; cases parts

/-- The Strings of each browser's engine have room for the text of a Number. -/
theorem has_room : ∀ p ∈ Page.browsers, 100 ≤ (Page.M p).limits.stringLength := by decide

/-- Their BigInts have room for 64 bits. -/
theorem has_bits : ∀ p ∈ Page.browsers, 64 ≤ (Page.M p).limits.bigIntBits := by decide

end Minify.Click
