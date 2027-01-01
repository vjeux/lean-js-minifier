import Minify.Minify
import Minify.Search.Certify

/-!
# Minifying a script for a page that waits for its visitor

`Pages.minify` lets the search look for a short script for which a certificate is found that `Watch.verify` says yes to, in the engine of each browser. Its theorem is about everything that the visitor can do, however often (spec 001 FR2, spec 010 FR7).
-/

namespace Minify

open Facts (Source)

/-- A page that waits for its visitor, in the engine of each browser, how its states are copied, and how the quick evaluator of the search shows it to a script. -/
structure Pages where
  watch : (p : EcmaEngine.Profile) → p ∈ Page.browsers → Watch p
  copies : ∀ p hp, Search.Copies (watch p hp)
  quick : Search.Quick.Page

/-- How many states a page can have at most when the search lists them. -/
def mostStates : Nat := 64

namespace Pages

/-- Two scripts can stand for each other on a page: in the engine of each browser they show the same in the same order, whatever the visitor does and however often, and no run of
either ends because the model gives up. -/
def Same (W : Pages) (src out : Source) : Prop :=
  ∀ p hp, (W.watch p hp).page.Interchangeable ((W.watch p hp).page.start src) ((W.watch p hp).page.start out)

/-- A page with a script in one engine, and where it waits for the first time. What the search goes by has the cells that were there before the script. -/
structure Loaded where
  p : EcmaEngine.Profile
  watch : Watch p
  /-- How many steps a run may take, also one of another script that is compared. -/
  budget : Nat
  setting : Option (Search.Setting watch)
  waiting : Option watch.Conf

def load (W : Pages) (src : Source) (p : EcmaEngine.Profile) (hp : p ∈ Page.browsers) : Loaded :=
  let w := W.watch p hp
  let c := w.page.start src
  ⟨p, w, budgetFor src, Search.settingOf (W.copies p hp) (budgetFor src) c, w.comesTo (budgetFor src) c⟩

/-- The same in the engine of each browser, side by side. -/
def loadAll (W : Pages) (src : Source) : List Loaded := (Page.browsers.attach.map fun p => Task.spawn fun _ => W.load src p.1 p.2).map Task.get

/-- Whether a certificate is found for another script, and fits. The answer is how many states the page has with both, or why there is none. What belongs to one state alone is done for
all of them at the same time, by the search and by the check. -/
def Loaded.compare (l : Loaded) (out : Source) : Except Search.Failure Nat :=
  match l.setting, l.waiting, l.watch.comesTo l.budget (l.watch.page.start out) with
  | some S, some w, some v => match Search.certify S mostStates w v with
    | .ok cert => match l.watch.verify S.inPage l.budget w v cert with
      | true => .ok cert.places.size
      | false => .error (.stopped "the certificate doesn't fit")
    | .error why => .error why
  | none, _, _ => .error (.stopped "some cell leads out of the page")
  | some _, none, _ => .error (.stopped "the page never waits with the first script")
  | some _, some _, none => .error (.stopped "the page never waits with the second script")

theorem compare_sound {W : Pages} {src out : Source} {p : EcmaEngine.Profile} {hp : p ∈ Page.browsers} {n : Nat} (h : (W.load src p hp).compare out = .ok n) :
    (W.watch p hp).page.Interchangeable ((W.watch p hp).page.start src) ((W.watch p hp).page.start out) := by
  unfold Loaded.compare at h
  split at h
  · next S w v _ hw hv =>
    split at h
    · split at h
      · next hc => exact Watch.verify_sound (Watch.comesTo_sound hw) (Watch.comesTo_sound hv) hc
      · cases h
    · cases h
  · cases h
  · cases h
  · cases h

/-- Whether that is so in each engine. -/
def agrees (loaded : List Loaded) (out : Source) : Bool := ((loaded.map fun l => Task.spawn fun _ => (l.compare out).isOk).map Task.get).all id

theorem agrees_sound {W : Pages} {src out : Source} (h : agrees (W.loadAll src) out = true) : W.Same src out := by
  intro p hp
  unfold agrees loadAll at h
  rw [List.map_map, List.map_map, List.map_map, List.all_map, List.all_eq_true] at h
  have here : ((W.load src p hp).compare out).isOk = true := h ⟨p, hp⟩ (List.mem_attach ..)
  cases hc : (W.load src p hp).compare out with
  | ok n => exact compare_sound hc
  | error => rw [hc] at here; cases here

/-- The minifier for a page. When the page never waits with the script, nothing is tried. -/
def minify (W : Pages) (src : Source) : Source :=
  let loaded := W.loadAll src
  match loaded.all fun l => l.waiting.isSome with
  | true => (Search.best W.quick (agrees loaded) none src).val
  | false => src

/-- spec 001 FR2: the script comes out as it is, or as one that can stand for it on the page, whatever the visitor does and however often. -/
theorem minify_correct (W : Pages) (src : Source) : W.minify src = src ∨ W.Same src (W.minify src) := by
  unfold minify
  simp only
  split
  · exact (Search.best W.quick (agrees (W.loadAll src)) none src).property.imp id agrees_sound
  · exact .inl rfl

end Pages

end Minify
