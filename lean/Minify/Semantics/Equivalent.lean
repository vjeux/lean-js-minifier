import Minify.Semantics.Behavior
import Minify.Source
import Run.Test262

/-!
# Equivalence of two sources

`Equivalent src out`: for every profile of lean-web's exact model, every script run and every stream
of choices, the two texts behave the same.

**This is not yet the definition of spec 010 FR6.** There the host keeps a contract (spec 010 FR5): it
only parses the text. Here a script run is any function from texts to configurations, also one that
shows the text itself, so for every change of a text there is a script run that tells the difference.
A source is equivalent to itself in this sense, and no transformation of it is. The contract comes with
milestone M1, before the first pass, and the main theorem changes with it.
-/

namespace Minify

open Ecma Ecma.Machine

/-- Two sources behave the same for every script run (spec 010 FR6, still without the contract of FR5). -/
def Equivalent (src out : Source) : Prop :=
  ∀ (p : EcmaEngine.Profile) (S : ScriptRun (Run.Test262.M p)),
    S.SameBehavior (S.start src) (S.start out)

namespace Equivalent

theorem refl (src : Source) : Equivalent src src :=
  fun _ S => ScriptRun.SameBehavior.refl (S.start src)

theorem symm {a b : Source} (h : Equivalent a b) : Equivalent b a :=
  fun p S => (h p S).symm

theorem trans {a b c : Source} (h₁ : Equivalent a b) (h₂ : Equivalent b c) : Equivalent a c :=
  fun p S => (h₁ p S).trans (h₂ p S)

end Equivalent

end Minify
