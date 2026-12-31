import Minify.Run.Same
import Minify.Source
import Run.Test262

/-!
# A page that only prints

The host that the first theorem is about (spec 010 FR2): lean-web's test host, with one algorithm more, which does what lean-web's runner does around
a script. It makes a realm, runs the script in it, reports what the script threw, and runs the jobs that are left. The script has all of
ECMA-262 with Annex B, and `print`; what it prints and what it throws is what can be seen.

This is no browser: there is no document and there are no events, so nothing comes in from outside but the clock and random numbers, and those are
choices of the run. A host that has events comes with lean-web's web platform.
-/

namespace Minify.Page

open Ecma Ecma.Machine Ecma.Notation

/-- `Page.Main ( _sourceText_ )`: a page loads its script. -/
def mainAlg : Alg := Host.Test.operation n%"Page.Main" [n%"sourceText"] [
  .let_ 1 n%"context" (.mustBeNormal (.call n%"TestHost.NewRealm" [])),
  .let_ 2 n%"result" (.call n%"TestHost.RunScript" [.var n%"context", .var n%"sourceText", .lit .undefined]),
  .if_ 3 (.isA (.var n%"result") (.kind .list)) [
    .perform 0x0301 (.call n%"HostReportError" [.prim .first [.var n%"result"]])] [
    .if_ 0x0302 (.isA (.var n%"result") (.completion .abrupt .any)) [
      .perform 0x030201 (.call n%"HostReportError" [.field (.var n%"result") n%"Value"])] []],
  .perform 4 (.call n%"TestHost.RunTasks" []),
  .return_ 5 (.lit (.enum n%"unused"))]

/-- The test host with that algorithm. -/
def host : Notation.Program :=
  { Host.Test.program with algs := .ofEntries (Host.Test.program.algs.toList ++ [(mainAlg.id, mainAlg)]) }

/-- ES2026 with Annex B and the host, ready to run. -/
def program (p : EcmaEngine.Profile) : Machine.Program :=
  let es := Run.Test262.inZones p.timeZones Ecma.Gen.Es2026.AnnexB.program
  match Run.Test262.withHost es EcmaParse.Es2026.AnnexB.edition.ops host with
  | .ok P => P
  | .error _ => { parser := EcmaParse.Es2026.AnnexB.edition.ops }

/-- What the implementation answers where the standard leaves it a choice. -/
abbrev M (p : EcmaEngine.Profile) : Model := Run.Test262.M p

/-- What the host does. -/
abbrev H (p : EcmaEngine.Profile) : HostOps (M p) := (Host.Test.environment (M p)).toOps

/-- A page that loads the script `src`. Where the page can't even start, nothing runs. -/
def start (p : EcmaEngine.Profile) (P : Machine.Program) (src : Source) : Config (M p) (H p) :=
  match Machine.start P (H p) n%"Page.Main" [.text ((M p).strOfUnits src)] {} with
  | .ok c => c
  | .error _ => ⟨[], [], 0, (M p).empty, {}, 0⟩

/-- The page as a script run. The clock starts when the page does. -/
def page (p : EcmaEngine.Profile) (P : Machine.Program := program p) : ScriptRun (M p) where
  P := P
  H := H p
  start := start p P
  observe c := Host.Observation.ofLedger c.host.ledger "" .completed

/-- The engines of browsers. -/
def browsers : List EcmaEngine.Profile := [.v8, .spidermonkey, .javascriptcore]

/-- Two scripts behave the same on this page, in each of the browsers' engines and for every list of choices. -/
def Same (src out : Source) : Prop :=
  ∀ p ∈ browsers, (page p).SameBehavior ((page p).start src) ((page p).start out)

theorem Same.refl (src : Source) : Same src src := fun _ _ => .refl _
theorem Same.symm {a b : Source} (h : Same a b) : Same b a := fun p hp => (h p hp).symm
theorem Same.trans {a b c : Source} (h : Same a b) (h' : Same b c) : Same a c := fun p hp => (h p hp).trans (h' p hp)

/-! ## The check -/

/-- What a script shows in one engine, when it runs to its end within the budget and asks for no choice. -/
def result (budget : Nat) (src : Source) (p : EcmaEngine.Profile) : Option Shown :=
  let S := page p
  S.finish budget (S.start src)

/-- The same for the engine of each browser, side by side. -/
def results (budget : Nat) (src : Source) : List (Option Shown) :=
  (browsers.map fun p => Task.spawn fun _ => result budget src p).map Task.get

/-- Whether two runs both ended and show the same. -/
def isSame : Option Shown → Option Shown → Bool
  | some a, some b => decide (a = b)
  | _, _ => false

/-- Whether that is so in each engine. -/
def agree : List (Option Shown) → List (Option Shown) → Bool
  | [], [] => true
  | a :: as, b :: bs => isSame a b && agree as bs
  | _, _ => false

theorem results_eq (budget : Nat) (src : Source) : results budget src = browsers.map (result budget src) := by
  unfold results
  rw [List.map_map]
  rfl

theorem agree_map {f g : EcmaEngine.Profile → Option Shown} : ∀ {ps : List EcmaEngine.Profile}, agree (ps.map f) (ps.map g) = true →
    ∀ p ∈ ps, isSame (f p) (g p) = true
  | [], _, _, hp => by cases hp
  | q :: ps, h, p, hp => by
    simp only [List.map_cons, agree, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h.1
    · exact agree_map h.2 p hp

/-- spec 030 FR12: a script whose runs agree with those of another one behaves as that one does. -/
theorem check_sound {budget : Nat} {src out : Source} (h : agree (results budget src) (results budget out) = true) : Same src out := by
  intro p hp
  rw [results_eq, results_eq] at h
  refine ScriptRun.sameRun_sound (budget := budget) ?_
  have := agree_map h p hp
  unfold isSame at this
  unfold ScriptRun.sameRun
  split at this
  · next a b ha hb =>
    rw [show (page p).finish budget ((page p).start src) = some a from ha, show (page p).finish budget ((page p).start out) = some b from hb]
    exact this
  · cases this

end Minify.Page
