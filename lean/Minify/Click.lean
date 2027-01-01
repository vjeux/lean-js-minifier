import Minify.Minify
import Minify.Search.Certify

/-!
# Minifying a script for the page with a button

`Click.minify` tries what the search proposes, the shortest first, and takes the first script for which a certificate is found that `verify` says yes to, in
the engine of each browser. Its theorem is about any number of clicks (spec 001 FR2, spec 010 FR7).
-/

namespace Minify.Click

open Ecma Ecma.Machine

/-- Two scripts can stand for each other on the page with a button: in the engine of each browser and however often the visitor clicks they show the same,
in the same order, and no run of either ends because the model gives up. -/
def Same (src out : Source) : Prop :=
  ∀ p ∈ Page.browsers, (page p).Interchangeable ((page p).start src) ((page p).start out)

/-- How many clicks are tried until a state of the page has to come back. -/
def mostClicks : Nat := 64

/-- Whether a certificate is found for one engine, and fits. -/
def agreesIn (budget : Nat) (src out : Source) (p : EcmaEngine.Profile) : Bool :=
  let P := (program p).plain
  let c := start p P src
  let d := start p P out
  match Search.certify P budget mostClicks c d with
  | some cert => verify P budget c d cert
  | none => false

/-- The same for the engine of each browser, side by side. -/
def agrees (budget : Nat) (src out : Source) : Bool :=
  ((Page.browsers.map fun p => Task.spawn fun _ => agreesIn budget src out p).map Task.get).all id

theorem agrees_sound {budget : Nat} {src out : Source} (h : agrees budget src out = true) : Same src out := by
  intro p hp
  have : agreesIn budget src out p = true := by
    unfold agrees at h
    rw [List.map_map, List.all_map, List.all_eq_true] at h
    exact h p hp
  unfold agreesIn at this
  simp only at this
  split at this
  · exact verify_sound (summaries_right hp) this
  · cases this

/-- The minifier for this page. -/
def minify (src : Source) : Source := firstOf (agrees budget src) src (shorter src none)

/-- spec 001 FR2: the script comes out as it is, or as one that can stand for it on this page, however often the visitor clicks. -/
theorem minify_correct (src : Source) : minify src = src ∨ Same src (minify src) := (firstOf_spec (shorter src none)).imp id agrees_sound

end Minify.Click
