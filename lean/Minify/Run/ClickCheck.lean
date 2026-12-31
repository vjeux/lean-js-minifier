import EcmaEngine.Returns
import Minify.Run.ClickHost
import Minify.Run.Together
import Facts.Table

/-!
# Any number of clicks

A certificate lists the states of a page with a button: small copies of what two scripts have in memory when they wait for the visitor. In each, one
click leads both scripts to the next state of the list, and both show the same on the way. `verify` checks that by running one click from each state. Then the
two scripts show the same after any number of clicks (`verify_sound`). Who made the certificate doesn't matter (spec 001 FR5).
-/

namespace Minify

open Ecma Ecma.Machine EcmaEngine Facts

/-- A program that takes every step of the text has no shortcuts. -/
theorem plain_plain (P : Machine.Program) : Plain P.plain := by
  intro a q h
  rw [EcmaEngine.ShortcutCorrect.def?_plain] at h
  cases hd : P.def? a with
  | none => rw [hd] at h; cases h
  | some d => rw [hd] at h; cases d <;> cases h; rfl

/-- What a ledger has logged by a step, when its entries are in the order of their steps. -/
def logged? (l : Host.Ledger) (k : Nat) : Option (List Entry) :=
  let ts := (effectsOf l).merge (errorsOf l) fun a b => a.1 ≤ b.1
  if ts.Pairwise (fun a b => a.1 < b.1) ∧ (∀ t ∈ ts, t.1 ≤ k) ∧ effectsOf l = ts.filter (fun t => t.2.isEffect) ∧
      errorsOf l = ts.filter (fun t => !t.2.isEffect) then some (ts.map (·.2)) else none

theorem logged?_spec {l : Host.Ledger} {k : Nat} {es : List Entry} (h : logged? l k = some es) : Logged l k es := by
  unfold logged? at h
  simp only at h
  split at h
  · next hc => exact ⟨_, ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩, Option.some.inj h⟩
  · cases h

namespace Click

open Host.Test

section
variable (p : EcmaEngine.Profile)

abbrev Conf := Config (Page.M p) (hostOps (Page.M p))

/-- The program of the page. It is made once, and given to what runs it. -/
abbrev Prog := Machine.Program

variable {p}

def quiet {M : Model} (s : State M) : Bool := s.jobs.isEmpty && s.tasks.isEmpty && s.timers.isEmpty && s.waiting.lists.isEmpty

theorem quiet_spec {M : Model} {s : State M} (h : quiet s = true) : Quiet s := by
  simp only [quiet, Bool.and_eq_true, List.isEmpty_iff] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- What the second host has logged, when the first has logged nothing and is as the second otherwise. -/
def sinceThen {M : Model} (s t : State M) (k' : Nat) : Option (List Entry) :=
  match s.ledger.effects.isEmpty && s.ledger.errors.isEmpty && decide (t.ledger.causes = s.ledger.causes) && decide (t.ledger.current = s.ledger.current) &&
    quiet s && quiet t with
  | true => logged? t.ledger k'
  | false => none

theorem sinceThen_spec {M : Model} {s t : State M} {k k' : Nat} {es : List Entry} (h : sinceThen s t k' = some es) : HostUnder es k k' s t := by
  unfold sinceThen at h
  split at h
  · next hc =>
    simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨he, hr⟩, hs⟩, hu⟩, h₁⟩, h₂⟩ := hc
    exact ⟨⟨[], Logged.nothing he hr k, by rw [List.append_nil]; exact logged?_spec h⟩, hs, hu, quiet_spec h₁, quiet_spec h₂⟩
  · cases h

def sameFrames (fs gs : List (Frame sorts)) : Bool := decide (fs = gs)

theorem sameFrames_spec {fs gs : List (Frame sorts)} (h : sameFrames fs gs = true) : fs = gs := of_decide_eq_true h

/-- What `c` has logged, when it is `a` with its cells where the table says. -/
def placed (t : Exact.Table) (a c : Conf p) : Option (List Entry) :=
  let σ : EcmaEngine.Store := a.store
  let τ : EcmaEngine.Store := c.store
  if h : t.goesBack τ.size = true then
    let F := t.filling τ.size h
    match decide (t.to.size = σ.size) && Exact.storeFits F σ τ && sameFrames c.frames (List.map F.frame a.frames) &&
      decide (c.context = a.context.map F.addr) && decide (c.agent = F.addr a.agent) with
    | true => sinceThen a.host c.host c.steps
    | false => none
  else none

/-- `c` is `a` with its cells elsewhere, and has logged `es`. -/
def Placed (es : List Entry) (a c : Conf p) : Prop := ∃ F : Filling sorts, F.Pure ∧ Under (M := Page.M p) F (Exact.Filled F) (HostUnder es) a c

theorem placed_spec {t : Exact.Table} {a c : Conf p} {es : List Entry} (h : placed t a c = some es) : Placed es a c := by
  unfold placed at h
  simp only at h
  split at h
  · next hb =>
    split at h
    · next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨hs, hf⟩, hr⟩, hx⟩, ha⟩ := hc
      exact ⟨t.filling _ hb, t.filling_pure _ hb, sameFrames_spec hr, hx, ha, Exact.storeFits_spec hs hb hf, sinceThen_spec h⟩
    · cases h
  · cases h

theorem Placed.comp {es es' : List Entry} {a b c : Conf p} (h : Placed es' a b) (h' : Placed es b c) : Placed (es ++ es') a c := by
  obtain ⟨F, hF, h⟩ := h
  obtain ⟨G, hG, h'⟩ := h'
  exact ⟨G.comp F, Filling.comp_pure G F, h.comp hF hG h' (fun h h' => Exact.Filled.comp hF hG h h') fun h h' => HostUnder.comp h h'⟩

/-! ## One click -/

/-- From a page that waits, one click and all that follows, until the page waits again. -/
def clicked (P : Prog) (budget : Nat) (a : Conf p) : Option (Conf p) :=
  match proven P allowed a with
  | true => match plainStep P (hostOps (Page.M p)) a with
    | .needs _ f => match f click with
      | some c => follow P (hostOps (Page.M p)) allowed budget c
      | none => none
    | _ => none
  | false => none

/-- One click on any page in the state `a` leads to a page in the state `w`, and nothing else can happen there. -/
theorem clicked_sound {P : Prog} (hP : Plain P) {budget : Nat} {a w c : Conf p} {es : List Entry} (h : clicked P budget a = some w) (hc : Placed es a c) :
    ∃ f, step P (hostOps (Page.M p)) c = .needs c f ∧ (∀ ch, ch ≠ click → f ch = none) ∧
      ∃ c' w', f click = some c' ∧ Comes P (hostOps (Page.M p)) c' w' ∧ Placed es w w' := by
  obtain ⟨F, hF, hu⟩ := hc
  have hs : Fills (Page.M p) F (Exact.Filled F) := Exact.fills p _ F
  have hH : HostGoes (hostOps (Page.M p)) F (Exact.Filled F) (HostUnder es) allowed := host_goes hs hF es
  unfold clicked at h
  split at h
  · next hp =>
    split at h
    · next x g hn =>
      split at h
      · next c₁ hg =>
        have hw : Waits P (hostOps (Page.M p)) allowed a g := ⟨hp, x, hn⟩
        obtain ⟨f, hf, each⟩ := hw.under hP hs hF hH (HostUnder.lasts es) hu
        refine ⟨f, hf, fun ch hne => ?_, ?_⟩
        · rcases each ch with ⟨_, h₂⟩ | ⟨c, d, h₁, _, _⟩
          · exact h₂
          · exact absurd (List.mem_singleton.1 (hw.only asks_for h₁)) hne
        · rcases each click with ⟨h₁, _⟩ | ⟨c, d, h₁, h₂, hu⟩
          · rw [hg] at h₁; cases h₁
          · rw [hg] at h₁; cases h₁
            obtain ⟨w', hw', hu⟩ := follow_sound hP hs hF hH (HostUnder.lasts es) h hu
            exact ⟨d, w', h₂, hw', F, hF, hu⟩
      · cases h
    · cases h
  · cases h

/-! ## The states of two scripts -/

/-- A state of the page with each of two scripts, the state that a click leads to, and where the cells of that one are after the click. -/
structure Place (p : EcmaEngine.Profile) where
  one : Conf p
  two : Conf p
  next : Nat
  tableOne : Exact.Table
  tableTwo : Exact.Table

/-- Whether nothing was logged yet. -/
def isFresh (a : Conf p) : Bool := a.host.ledger.effects.isEmpty && a.host.ledger.errors.isEmpty

theorem isFresh_spec {a : Conf p} (h : isFresh a = true) (k : Nat) : Logged a.host.ledger k [] := by
  simp only [isFresh, Bool.and_eq_true, List.isEmpty_iff] at h
  exact Logged.nothing h.1 h.2 k

/-- Whether a click leads both scripts to the next state, and both show the same on the way. -/
def turns (P : Prog) (budget : Nat) (places : Array (Place p)) (x : Place p) : Bool :=
  match isFresh x.one && isFresh x.two && decide (x.one.host.ledger.causes = x.two.host.ledger.causes), clicked P budget x.one, clicked P budget x.two,
    places[x.next]? with
  | true, some w, some v, some y => match placed x.tableOne y.one w, placed x.tableTwo y.two v with
    | some es, some es' => decide (es = es')
    | _, _ => false
  | _, _, _, _ => false

/-- What a page shows that is in a state of a certificate. -/
theorem Placed.shown {es : List Entry} {a c : Conf p} (h : Placed es a c) (hf : isFresh a = true) :
    shown (Host.Observation.ofLedger c.host.ledger "" .completed) = view a.host.ledger.causes es := by
  obtain ⟨F, _, hu⟩ := h
  obtain ⟨ms, h₁, h₂⟩ := hu.host.logged
  obtain rfl : ms = [] := h₁.unique.symm.trans (isFresh_spec hf 0).unique
  rw [h₂.shown, hu.host.causes, List.append_nil]

/-- Two pages in the same state of a certificate, which have shown the same. -/
def Both (places : Array (Place p)) (c d : Conf p) : Prop :=
  ∃ (i : Nat) (x : Place p) (es : List Entry), places[i]? = some x ∧ Placed es x.one c ∧ Placed es x.two d

theorem turns_sound {P : Prog} (hP : Plain P) {budget : Nat} {places : Array (Place p)} 
    (h : ∀ (i : Nat) (x : Place p), places[i]? = some x → turns P budget places x = true)
    {start : List Nat → Conf p} :
    ScriptRun.InStep { P, H := hostOps (Page.M p), start, observe := fun c => Host.Observation.ofLedger c.host.ledger "" .completed }
      fun c d => ∃ w v, Comes P (hostOps (Page.M p)) c w ∧ Comes P (hostOps (Page.M p)) d v ∧ Both places w v := by
  rintro c d ⟨w, v, hc, hd, i, x, es, hi, hw, hv⟩
  have hx := h i x hi
  unfold turns at hx
  split at hx
  · next w₁ v₁ y hs hw₁ hv₁ hy =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨⟨hs₁, hs₂⟩, hs⟩ := hs
    split at hx
    · next ms ms' hm hm' =>
      obtain rfl := of_decide_eq_true hx
      obtain ⟨f, hf, no, c', w', hc', hcw, hw'⟩ := clicked_sound hP hw₁ hw
      obtain ⟨g, hg, no', d', v', hd', hdv, hv'⟩ := clicked_sound hP hv₁ hv
      refine ⟨w, f, v, g, hc, hf, hd, hg, ?_, fun ch => ?_⟩
      · exact (hw.shown hs₁).trans ((congrArg (view · es) hs).trans (hv.shown hs₂).symm)
      · by_cases hch : ch = click
        · subst hch
          exact .inr ⟨c', d', hc', hd', w', v', hcw, hdv, x.next, y, es ++ ms, hy, (placed_spec hm).comp hw', (placed_spec hm').comp hv'⟩
        · exact .inl ⟨no ch hch, no' ch hch⟩
    · cases hx
  · cases hx

/-! ## The check -/

/-- What shows that two scripts behave the same: the states of the page with either, which of them comes first, and where its cells are then. -/
structure Certificate (p : EcmaEngine.Profile) where
  places : Array (Place p)
  first : Nat
  tableOne : Exact.Table
  tableTwo : Exact.Table

/-- Whether both pages come to the first state and show the same on the way, and each click leads from a state to a state. -/
def verify (P : Prog) (budget : Nat) (c d : Conf p) (cert : Certificate p) : Bool :=
  match cert.places[cert.first]?, comesTo P budget c, comesTo P budget d with
  | some x, some w, some v => match placed cert.tableOne x.one w, placed cert.tableTwo x.two v with
    | some es, some es' => decide (es = es') && cert.places.all (turns P budget cert.places)
    | _, _ => false
  | _, _, _ => false
where
  /-- Where a page first waits for the visitor. Here every step counts, also one without a proof. -/
  comesTo (P : Prog) : (budget : Nat) → Conf p → Option (Conf p)
    | 0, _ => none
    | n + 1, c => match step P (hostOps (Page.M p)) c with
      | .next c' => comesTo P n c'
      | .needs _ _ => some c
      | .done _ _ => none
      | .stop _ _ => none

theorem comesTo_sound {P : Prog} : ∀ {n : Nat} {c w : Conf p}, verify.comesTo P n c = some w → Comes P (hostOps (Page.M p)) c w
  | 0, _, _, h => by cases h
  | n + 1, c, w, h => by
    unfold verify.comesTo at h
    split at h
    · next hc => exact .next hc (comesTo_sound h)
    · cases h; exact .here
    · cases h
    · cases h

/-- spec 010 FR7: two pages that a certificate fits can stand for each other, however often the visitor clicks. -/
theorem verify_sound {P : Prog} (hP : Plain P) {budget : Nat} {start : List Nat → Conf p} {c d : Conf p} {cert : Certificate p}
    (h : verify P budget c d cert = true) :
    ScriptRun.Interchangeable { P, H := hostOps (Page.M p), start, observe := fun c => Host.Observation.ofLedger c.host.ledger "" .completed } c d := by
  unfold verify at h
  split at h
  · next x w v hx hw hv =>
    split at h
    · next es es' h₁ h₂ =>
      rw [Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true_iff_forall_mem] at h
      obtain ⟨rfl, all⟩ := h
      refine ((turns_sound hP fun i y hy => all y (Array.mem_of_getElem? hy)).together (c := c) (d := d) ⟨w, v, comesTo_sound hw, comesTo_sound hv, _, x, es, hx, placed_spec h₁, placed_spec h₂⟩).interchangeable
    · cases h
  · cases h

end

end Click

end Minify
