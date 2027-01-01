import EcmaEngine.Returns
import Facts.Cases
import Facts.Follow
import Facts.Table
import Facts.Zones
import Minify.Run.Logged
import Minify.Run.Page
import Minify.Run.Together

/-!
# Pages that wait for their visitor

A page that waits again and again never ends. So a certificate for two scripts lists states of the page: small copies of what either script has in memory while the page waits. A
state can have unknowns in it: "the count is some Number" is one state, and it stands for the page after any number of clicks. For each event that can happen in a state, a tree
of cases says to which state of the list it leads (`Facts.Cases`): one where the count is more than 10, and one where it isn't. `Watch.verify` runs both scripts once for each
leaf. On the way both have to log the same, and while they wait one has to see the same, whatever the unknowns are. Then the two scripts show the same, however many events there
are (`Watch.verify_sound`). Who made the certificate doesn't matter (spec 001 FR5, spec 030 FR13).

What a page brings for that is a `Watch`.
-/

namespace Minify

open Ecma Ecma.Machine EcmaEngine Facts

/-- What the unknowns are. -/
abbrev Unknowns := Ref → Option (LanguageValue sorts)

/-- The values of some unknowns. -/
abbrev Values := List (LanguageValue sorts)

instance (p : EcmaEngine.Profile) : DecidableEq (Value (Page.M p)) := inferInstanceAs (DecidableEq (Val sorts))

/-! ## What a page brings -/

/-- A page that waits for its visitor again and again, and what it takes to run it with unknowns: a host for such a run, which does what the page's own host does with any values in
the place of the unknowns. -/
structure Watch (p : EcmaEngine.Profile) where
  page : ScriptRun (Page.M p)
  /-- What the host of a run with unknowns keeps, -/
  Kept : Type
  /-- what can happen there, as far as it is known, -/
  Event : Type
  [decideEvent : DecidableEq Event]
  /-- and what it does, when the page's agent is at `agent`. -/
  op : Knowledge sorts → (agent : Ref) → AlgId → List (Val sorts) → Nat → EcmaEngine.Store → Kept → HostAnswer (Page.M p) Kept Event
  /-- Whether the addresses that it keeps are below a number. -/
  inside : Knowledge sorts → (agent : Ref) → Nat → Kept → Bool
  /-- What it has logged, -/
  said : Kept → List (Said sorts)
  /-- and the causes that there are. -/
  causes : Kept → Host.Causes
  /-- The page has logged these entries, and then what the run with unknowns has. What both hosts keep goes together under a filling, after so many steps of each run. -/
  Beside : List Entry → (agent : Ref) → Filling sorts → Nat → Nat → Kept → page.H.State → Prop
  /-- Which event a choice of the page is, when the unknowns are these. -/
  isEvent : Unknowns → page.H.Choice → Event → Prop
  /-- All that can happen where an operation waits. -/
  events : AlgId → List (Val sorts) → EcmaEngine.Store → Kept → List Event
  /-- What one sees while the page waits, besides the log, as far as it is known, -/
  Sight : Type
  [decideSight : DecidableEq Sight]
  sight : Knowledge sorts → EcmaEngine.Store → Kept → Option Sight
  /-- and its text, when the unknowns are these. -/
  text : Unknowns → Sight → String
  /-- Whether the host keeps after an event what it keeps in a state, where a filling says what the unknowns of the state are and where its cells are. -/
  fits : Filling sorts → (state after : Kept) → Bool
  /-- What the page has logged when it waits for the first time, if its host keeps then what it keeps in a state. -/
  begins : (agent : Ref) → Filling sorts → (state : Kept) → page.H.State → (steps : Nat) → Option (List Entry)
  /-- The page has the steps of the standard that the summaries speak of. -/
  right : ∀ s ∈ (Summary.all : List (Summary (Page.M p))), s.Right page.P
  lasts : ∀ es agent F, Lasts (Beside es agent F)
  /-- Another filling that says the same of what is kept and of what was logged does as well. -/
  agrees : ∀ {K es agent F G n k k' s t}, Agree K n F G → F.unknown = G.unknown ∨ said s = [] → inside K agent n s = true → Beside es agent F k k' s t → Beside es agent G k k' s t
  /-- The page's host does what the other one does. -/
  goes : ∀ {K F}, Filling.Knows (M := Page.M p) F K → ∀ es agent, HostGoes (M := Page.M p) { State := Kept, Choice := Event, op := op K agent } page.H
    (fun _ _ => isEvent F.unknown) F (Exact.Filled F) (Beside es agent F)
  /-- Each choice of the page is an event. What an event brings with it, such as a text that somebody types, would have to be an unknown here. -/
  total : ∀ ch, ∃ x, ∀ u, isEvent u ch x
  no_other : ∀ {K agent a args k σ s f}, op K agent a args k σ s = .choose f → ∀ x, x ∉ events a args σ s → f x = none
  shown : ∀ {K F}, Filling.Knows (M := Page.M p) F K → ∀ {es agent k σ s x} {c : Config (Page.M p) page.H}, Exact.Filled F σ c.store → Beside es agent F k c.steps s c.host →
    said s = [] → sight K σ s = some x → Minify.shown (page.observe c) = view (causes s) es (text F.unknown x)
  fits_sound : ∀ {T b w}, fits T b w = true → ∀ {es agent agent' G k k' t}, T.addr agent' = agent → Beside es agent G k k' w t →
    Beside (es ++ (said w).map (Said.entry (M := Page.M p) G.unknown)) agent' (G.comp T) 0 k' b t
  begins_sound : ∀ {agent T b t k es}, begins agent T b t k = some es → Beside es agent T 0 k b t

namespace Watch

variable {p : EcmaEngine.Profile} (W : Watch p)

instance : DecidableEq W.Event := W.decideEvent
instance : DecidableEq W.Sight := W.decideSight

/-- What the page runs. -/
abbrev Conf := Config (Page.M p) W.page.H

/-- The host of a run with unknowns. -/
@[reducible] def host (K : Knowledge sorts) (agent : Ref) : HostOps (Page.M p) := { State := W.Kept, Choice := W.Event, op := W.op K agent }

/-- What is run in place of the page, with unknowns. -/
abbrev Small (K : Knowledge sorts) (agent : Ref) := Config (Page.M p) (W.host K agent)

/-! ## States -/

/-- A state of a page that waits. -/
structure State where
  frames : List (Frame sorts)
  context : List Ref
  agent : Ref
  store : EcmaEngine.Store
  host : W.Kept

variable {W}

/-- A state as what is run with unknowns. -/
def State.small (a : W.State) (K : Knowledge sorts) : W.Small K a.agent := ⟨a.frames, a.context, a.agent, a.store, a.host, 0⟩

/-- Whether all addresses in a state are those of cells that it has. -/
def State.closed (a : W.State) (K : Knowledge sorts) : Bool := Exact.within (answers := Intl.Zones.answers p) K (W.inside K a.agent) (a.small K)

variable (p) in
/-- What is known in a state: the shapes of its unknowns. -/
def knownIn (us : List (Nat × Shape)) : Knowledge sorts := Knowledge.free (M := Page.M p) us

variable (p) in
/-- What the unknowns of a state are. -/
def unknowns (us : List (Nat × Shape)) (xs : Values) : Unknowns := unknownOf (M := Page.M p) us xs

/-- The page `c` is in the state `a`, where the filling says what its unknowns are and where its cells are. It has logged `es` until now. -/
structure Is (es : List Entry) (F : Filling sorts) (a : W.State) (c : W.Conf) : Prop where
  frames : c.frames = a.frames.map F.frame
  context : c.context = a.context.map F.addr
  agent : c.agent = F.addr a.agent
  store : Exact.Filled F a.store c.store
  host : W.Beside es a.agent F 0 c.steps a.host c.host

theorem Is.under {es : List Entry} {F : Filling sorts} {a : W.State} {c : W.Conf} (h : Is es F a c) (K : Knowledge sorts) :
    Under (M := Page.M p) (H := W.host K a.agent) (H' := W.page.H) F (Exact.Filled F) (W.Beside es a.agent F) (a.small K) c :=
  ⟨h.frames, h.context, h.agent, h.store, h.host⟩

/-- The same state under a filling that says the same of it. -/
theorem Is.agree {K : Knowledge sorts} {es : List Entry} {F G : Filling sorts} {a : W.State} {c : W.Conf} (h : Is es F a c) (ha : a.closed K = true) (hs : W.said a.host = [])
    (hA : Agree K a.store.size F G) (he : F.addr = G.addr) : Is es G a c := by
  simp only [State.closed, Exact.within, Bool.and_eq_true] at ha
  obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := ha
  exact {
    frames := h.frames.trans (hA.frames h₂)
    context := h.context.trans (Exact.context_agree hA h₃)
    agent := h.agent.trans (hA.addr _ (by simpa only [State.small, Nat.blt_eq] using h₄))
    store := h.store.agree hA he h₁
    host := W.agrees hA (.inr hs) h₅ h.host }

/-- The page `c` is in the state `a`, where its unknowns `us` are `xs`. It has logged `es` until now. -/
structure Placed (us : List (Nat × Shape)) (es : List Entry) (xs : Values) (a : W.State) (c : W.Conf) : Prop where
  fit : Fit (M := Page.M p) us xs
  is : ∃ F : Filling sorts, F.unknown = unknowns p us xs ∧ Is es F a c

/-! ## What happens in a state -/

/-- Whether the page waits in a state, and nothing can happen there but these events. -/
def covers (K : Knowledge sorts) (a : W.State) (xs : List W.Event) : Bool :=
  match Knowledge.step (M := Page.M p) K W.page.P (W.host K a.agent) (a.small K), Knowledge.calls (M := Page.M p) K W.page.P (a.small K) with
  | .needs _ _, some (alg, args, σ) => (W.events alg args σ a.host).all fun x => decide (x ∈ xs)
  | _, _ => false

/-- Where an event leads, with all that follows, until the page waits again. -/
def after (budget : Nat) (K : Knowledge sorts) (a : W.State) (x : W.Event) : Option (W.Small K a.agent) :=
  match Knowledge.step (M := Page.M p) K W.page.P (W.host K a.agent) (a.small K) with
  | .needs _ f => match f x with
    | some c => Exact.follow (answers := Intl.Zones.answers p) K Summary.all W.page.P (W.host K a.agent) (W.inside K a.agent) budget c
    | none => none
  | _ => none

section
variable {K : Knowledge sorts} {F : Filling sorts} {es : List Entry} {a : W.State} {c : W.Conf} (h : Is es F a c) (hF : Filling.Knows (M := Page.M p) F K)
include h hF

/-- What waits in a run with unknowns waits on the page, and goes on alike with each choice. -/
theorem Is.waits {x : W.Small K a.agent} {f : W.Event → Option (W.Small K a.agent)}
    (hn : Knowledge.step (M := Page.M p) K W.page.P (W.host K a.agent) (a.small K) = .needs x f) :
    ∃ f', step W.page.P W.page.H c = .needs c f' ∧ ∀ ch y, W.isEvent F.unknown ch y → (f y = none ∧ f' ch = none) ∨
      ∃ c₁ d₁, f y = some c₁ ∧ f' ch = some d₁ ∧ Under (M := Page.M p) (H := W.host K a.agent) (H' := W.page.H) F (Exact.Filled F) (W.Beside es a.agent F) c₁ d₁ :=
  Exact.waits_under (answers := Intl.Zones.answers p) (to := fun F _ _ => W.isEvent F.unknown) (HR := W.Beside es a.agent) hF (W.goes hF es a.agent) (W.lasts es a.agent F) hn
    (h.under K)

/-- spec 030 FR13: no other event can happen on the page. -/
theorem Is.covered {xs : List W.Event} (hc : covers K a xs = true) :
    ∃ f', step W.page.P W.page.H c = .needs c f' ∧ ∀ ch y, W.isEvent F.unknown ch y → y ∉ xs → f' ch = none := by
  unfold covers at hc
  split at hc
  case h_2 => cases hc
  next x f alg args σ hn hcalls =>
  obtain ⟨f', hf', each⟩ := h.waits hF hn
  refine ⟨f', hf', fun ch y hy hne => ?_⟩
  obtain ⟨alg', args', σ', g, hcalls', hg, hfg⟩ := needs_calls (M := Page.M p) hn
  obtain ⟨rfl, rfl, rfl⟩ : alg' = alg ∧ args' = args ∧ σ' = σ := by
    have := hcalls'.symm.trans hcalls
    cases this; exact ⟨rfl, rfl, rfl⟩
  have none_ : f y = none := hfg y (W.no_other hg y fun hm => hne (of_decide_eq_true (List.all_eq_true.1 hc y hm)))
  rcases each ch y hy with ⟨-, h⟩ | ⟨_, _, h, -⟩
  · exact h
  · rw [none_] at h; cases h

/-- An event leads any page in the state `a` to a page that is what the run with unknowns gives, with values in their place. -/
theorem Is.goes (hK : Knowledge.Closed (M := Page.M p) K) {budget : Nat} {x : W.Event} {w : W.Small K a.agent} (ha : after budget K a x = some w) {ch : W.page.H.Choice}
    (hx : W.isEvent F.unknown ch x) :
    ∃ f c' w' G, step W.page.P W.page.H c = .needs c f ∧ f ch = some c' ∧ Comes W.page.P W.page.H c' w' ∧ G.unknown = F.unknown ∧ Filling.Knows (M := Page.M p) G K ∧
      Under (M := Page.M p) (H := W.host K a.agent) (H' := W.page.H) G (Exact.Filled G) (W.Beside es a.agent G) w w' := by
  unfold after at ha
  split at ha
  case h_2 => cases ha
  next y f hn =>
  split at ha
  case h_2 => cases ha
  next c₁ hc₁ =>
  obtain ⟨f', hf', each⟩ := h.waits hF hn
  rcases each ch x hx with ⟨h, -⟩ | ⟨c₂, d, h, hd, hu⟩
  · rw [hc₁] at h; cases h
  · rw [hc₁] at h; cases h
    obtain ⟨w', G, hw', hG, hGK, hu', -⟩ := Exact.follow_sound (answers := Intl.Zones.answers p) (to := fun F _ _ => W.isEvent F.unknown) (HR := W.Beside es a.agent) W.right
      (W.lasts es a.agent) (fun hA hu hi h => W.agrees hA (.inl hu) hi h) hK (fun F hF => W.goes hF es a.agent) ha hF hu
    exact ⟨f', d, w', G, hf', hd, hw', hG, hGK, hu'⟩

end

/-! ## The next state -/

/-- Whether an event led to the state `b`, with its cells where the table says and `ys` for its unknowns. -/
def lands {K : Knowledge sorts} {agent : Ref} (t : Exact.Table) (us : List (Nat × Shape)) (ys : Values) (b : W.State) (w : W.Small K agent) : Bool :=
  let τ : EcmaEngine.Store := w.store
  let frames : List (Frame sorts) := w.frames
  if h : t.goesBack τ.size = true then
    let F := t.filling τ.size h (unknowns p us ys)
    decide (t.to.size = b.store.size) && Exact.storeFits F b.store τ && decide (frames = b.frames.map F.frame) && decide (w.context = b.context.map F.addr) &&
      decide (w.agent = F.addr b.agent) && decide (F.addr b.agent = agent) && W.fits F b.host w.host && Knowledge.valuesFit (M := Page.M p) K us ys &&
      (List.range b.store.size).all fun r => (K.shape (F.addr r)).isNone
  else false

theorem lands_sound {K : Knowledge sorts} {agent : Ref} {t : Exact.Table} {us : List (Nat × Shape)} {ys : Values} {b : W.State} {w : W.Small K agent}
    (h : lands t us ys b w = true) (hb : b.closed (knownIn p us) = true) (hs : W.said b.host = []) {G : Filling sorts} (hG : Filling.Knows (M := Page.M p) G K) {es : List Entry}
    {w' : W.Conf} (hu : Under (M := Page.M p) (H := W.host K agent) (H' := W.page.H) G (Exact.Filled G) (W.Beside es agent G) w w') :
    Placed us (es ++ (W.said w.host).map (Said.entry (M := Page.M p) G.unknown)) (ys.map G.lang) b w' := by
  unfold lands at h
  simp only at h
  split at h
  case isFalse => cases h
  next hback =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hsize, hf⟩, hr⟩, hx⟩, ha⟩, ha'⟩, hhost⟩, hv⟩, hno⟩ := h
  have fit := valuesFit_sound (M := Page.M p) hG hv
  refine ⟨fit, ?_⟩
  generalize hF : t.filling _ hback (unknowns p us ys) = F at hf hr hx ha ha' hhost hno
  have hFu : F.unknown = unknowns p us ys := by rw [← hF]; rfl
  have filled : Exact.Filled F b.store w.store := by subst hF; exact Exact.storeFits_spec hsize hback hf
  -- the same addresses, and for the unknowns of the state what they are
  let N : Filling sorts := { addr := (G.comp F).addr, addr_inj := (G.comp F).addr_inj, unknown := unknowns p us (ys.map G.lang), math := (G.comp F).math }
  have hN : ∀ r, N.unknown r = (F.unknown r).map G.lang := fun r => by rw [hFu]; exact unknownOf_map (M := Page.M p) G.lang us ys r
  have knows : Filling.Knows (M := Page.M p) N (knownIn p us) := free_knows (M := Page.M p) rfl fit
  have same (r : Nat) (hr' : ((knownIn p us).shape r).isSome = true ∨ r < b.store.size) : (G.comp F).val (.sym r) = N.val (.sym r) := by
    cases hr : F.unknown r with
    | some v =>
      have h₁ : (G.comp F).unknown r = some (G.lang v) := by simp only [Filling.comp, hr]
      have h₂ : N.unknown r = some (G.lang v) := by rw [hN, hr]; rfl
      rw [(G.comp F).val_sym_unknown h₁, N.val_sym_unknown h₂]
    | none =>
      have h₂ : N.unknown r = none := by rw [hN, hr]; rfl
      rcases hr' with h | h
      · exact absurd h₂ (knows.unknown_ne r h)
      · have h₁ : (G.comp F).unknown r = none := by
          simp only [Filling.comp, hr]
          exact hG.known _ (Option.isNone_iff_eq_none.1 (List.all_eq_true.1 hno r (List.mem_range.2 h)))
        rw [(G.comp F).val_sym h₁, N.val_sym h₂]
  have is : Is (es ++ (W.said w.host).map (Said.entry (M := Page.M p) G.unknown)) (G.comp F) b w' := {
    frames := (hu.frames.trans (congrArg (List.map G.frame) hr)).trans ((List.map_map ..).trans (List.map_congr_left fun f _ => (Filling.comp_frame G F f).symm))
    context := (hu.context.trans (congrArg (List.map G.addr) hx)).trans (List.map_map ..)
    agent := hu.agent.trans (congrArg G.addr ha)
    store := filled.comp hu.store
    host := W.fits_sound hhost ha' hu.host }
  exact ⟨N, rfl, is.agree hb hs ⟨fun _ _ => rfl, same, fun _ _ => rfl⟩ rfl⟩

/-! ## The states of two scripts -/

/-- Where an event leads in one case: the next state, where the cells of both scripts are then, and what its unknowns are. -/
structure Turn where
  next : Nat
  tableOne : Exact.Table
  tableTwo : Exact.Table
  values : Values

variable (W) in
/-- A state of the page with each of two scripts. `unknowns` are the values that are not known there, the same for both, and `events` is all that can happen, each with its cases. -/
structure Place where
  unknowns : List (Nat × Shape)
  one : W.State
  two : W.State
  events : List (W.Event × Cases sorts Turn)

/-- Whether the terms are new to a state: their Symbols are none of its unknowns, and no cell of it is there. -/
def newTo (us : List (Nat × Shape)) (ts : List (Term sorts)) (a : W.State) : Bool := ts.all fun t => us.all (fun u => !Nat.beq u.1 t.ref) && Nat.ble a.store.size t.ref

/-- Whether an event leads both scripts from `a` and `b` to the next state in one case, and both log the same on the way. -/
def arrives (budget : Nat) (places : Array W.Place) (a b : W.State) (x : W.Event) (K : Knowledge sorts) (t : Turn) : Bool :=
  match places[t.next]?, after budget K a x, after budget K b x with
  | some y, some w, some v => decide (W.said w.host = W.said v.host) && lands t.tableOne y.unknowns t.values y.one w && lands t.tableTwo y.unknowns t.values y.two v
  | _, _, _ => false

theorem arrives_spec {budget : Nat} {places : Array W.Place} {a b : W.State} {x : W.Event} {K : Knowledge sorts} {t : Turn} (h : arrives budget places a b x K t = true) :
    ∃ y w v, places[t.next]? = some y ∧ after budget K a x = some w ∧ after budget K b x = some v ∧ W.said w.host = W.said v.host ∧
      lands t.tableOne y.unknowns t.values y.one w = true ∧ lands t.tableTwo y.unknowns t.values y.two v = true ∧
      Knowledge.valuesFit (M := Page.M p) K y.unknowns t.values = true := by
  unfold arrives at h
  split at h
  case h_2 => cases h
  next y w v hy hw hv =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨y, w, v, hy, hw, hv, h.1.1, h.1.2, h.2, ?_⟩
  have hl := h.1.2
  unfold lands at hl
  simp only at hl
  split at hl
  · simp only [Bool.and_eq_true] at hl; exact hl.1.2
  · cases hl

/-- Whether both copies of a state are whole, one sees the same in both, and all that can happen leads to a state of the list. -/
def turns (budget : Nat) (places : Array W.Place) (x : W.Place) : Bool :=
  let K := knownIn p x.unknowns
  let happening := x.events.map (·.1)
  x.one.closed K && x.two.closed K && (W.said x.one.host).isEmpty && (W.said x.two.host).isEmpty && decide (W.causes x.one.host = W.causes x.two.host) &&
    (match W.sight K x.one.store x.one.host, W.sight K x.two.store x.two.host with | some s, some t => decide (s = t) | _, _ => false) &&
    covers K x.one happening && covers K x.two happening &&
    x.events.all fun (e, cases) => newTo x.unknowns cases.terms x.one && newTo x.unknowns cases.terms x.two &&
      cases.check (M := Page.M p) (arrives budget places x.one x.two e) K

/-- The values of the terms come beside what a state has. -/
theorem goTo_agree {us : List (Nat × Shape)} {cs : Cases sorts Turn} {a : W.State} (hn : newTo us cs.terms a = true) (F : Filling sorts) (K : Knowledge sorts) :
    Agree (knownIn p us) a.store.size F (cs.goTo (M := Page.M p) F K).filling where
  addr r _ := congrFun (Cases.goTo_addr (M := Page.M p) cs F K).symm r
  sym r hr := by
    have hu : (cs.goTo (M := Page.M p) F K).filling.unknown r = F.unknown r := Cases.goTo_unknown (M := Page.M p) cs F K fun t ht e => by
      have h := List.all_eq_true.1 hn t ht
      simp only [Bool.and_eq_true, Nat.ble_eq] at h
      rcases hr with hr | hr
      · have hr : ((us.find? fun u => Nat.beq u.1 r).map (·.2)).isSome = true := hr
        cases hf : us.find? fun u => Nat.beq u.1 r with
        | none => rw [hf] at hr; cases hr
        | some u =>
          have h₁ := List.find?_some hf
          have h₂ := List.all_eq_true.1 h.1 u (List.mem_of_find?_eq_some hf)
          simp only [Nat.beq_eq] at h₁
          rw [h₁, e] at h₂
          simp at h₂
      · have h₂ : (a.store.size : Nat) ≤ t.ref := h.2
        have h₃ : (r : Nat) = t.ref := e
        exact absurd hr (Nat.not_lt.2 (h₃ ▸ h₂))
    have ha : (cs.goTo (M := Page.M p) F K).filling.addr r = F.addr r := congrFun (Cases.goTo_addr (M := Page.M p) cs F K) r
    cases h : F.unknown r with
    | some w => exact (F.val_sym_unknown h).trans (Filling.val_sym_unknown _ (hu.trans h)).symm
    | none => exact (F.val_sym h).trans ((congrArg Val.sym ha.symm).trans (Filling.val_sym _ (hu.trans h)).symm)
  math r hr := (Cases.goTo_math (M := Page.M p) cs F K fun t ht e => by
    have h := List.all_eq_true.1 hn t ht
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    rcases hr with hr | hr
    · cases hr
    · exact absurd hr (Nat.not_lt.2 (e ▸ h.2))).symm

/-- Two pages in the same state of a list, with the same values for its unknowns, which have logged the same. -/
def Both (places : Array W.Place) (c d : W.Conf) : Prop :=
  ∃ (i : Nat) (x : W.Place) (es : List Entry) (xs : Values), places[i]? = some x ∧ Placed x.unknowns es xs x.one c ∧ Placed x.unknowns es xs x.two d

/-- spec 030 FR13: two pages that are in the same state show the same, and each event leads both to the same state, or can happen in neither. -/
theorem turns_sound {budget : Nat} {places : Array W.Place} (h : ∀ (i : Nat) (x : W.Place), places[i]? = some x → turns budget places x = true) :
    W.page.InStep fun c d => ∃ w v, Comes W.page.P W.page.H c w ∧ Comes W.page.P W.page.H d v ∧ Both places w v := by
  have whole {x : W.Place} (hx : turns budget places x = true) : x.one.closed (knownIn p x.unknowns) = true ∧ x.two.closed (knownIn p x.unknowns) = true ∧
      W.said x.one.host = [] ∧ W.said x.two.host = [] ∧ W.causes x.one.host = W.causes x.two.host := by
    simp only [turns, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hx
    exact ⟨hx.1.1.1.1.1.1.1.1, hx.1.1.1.1.1.1.1.2, hx.1.1.1.1.1.1.2, hx.1.1.1.1.1.2, hx.1.1.1.1.2⟩
  rintro c d ⟨w, v, hc, hd, i, x, es, xs, hi, ⟨fit, F₁, hF₁, is₁⟩, ⟨-, F₂, hF₂, is₂⟩⟩
  have hx := h i x hi
  obtain ⟨closed₁, closed₂, silent₁, silent₂, causes⟩ := whole hx
  simp only [turns, Bool.and_eq_true] at hx
  obtain ⟨⟨⟨⟨-, seen⟩, covers₁⟩, covers₂⟩, each⟩ := hx
  have knows₁ : Filling.Knows (M := Page.M p) F₁ (knownIn p x.unknowns) := free_knows (M := Page.M p) hF₁ fit
  have knows₂ : Filling.Knows (M := Page.M p) F₂ (knownIn p x.unknowns) := free_knows (M := Page.M p) hF₂ fit
  have free : Knowledge.Closed (M := Page.M p) (knownIn p x.unknowns) := free_closed _
  have hu := hF₁.trans hF₂.symm
  obtain ⟨f, hf, no₁⟩ := is₁.covered knows₁ covers₁
  obtain ⟨g, hg, no₂⟩ := is₂.covered knows₂ covers₂
  refine ⟨w, f, v, g, hc, hf, hd, hg, ?_, fun ch => ?_⟩
  · split at seen
    · next s t hs ht =>
      obtain rfl := of_decide_eq_true seen
      rw [W.shown knows₁ is₁.store is₁.host silent₁ hs, W.shown knows₂ is₂.store is₂.host silent₂ ht, causes, hu]
    · cases seen
  · obtain ⟨e, he⟩ := W.total ch
    by_cases hm : e ∈ x.events.map (·.1)
    · obtain ⟨⟨e, cases⟩, listed, rfl⟩ := List.mem_map.1 hm
      have here := List.all_eq_true.1 each _ listed
      simp only [Bool.and_eq_true] at here
      obtain ⟨⟨new₁, new₂⟩, hcheck⟩ := here
      -- the values of the unknowns lead both to the same leaf
      obtain ⟨k₁, closed, hleaf⟩ := Cases.goTo_sound (M := Page.M p) knows₁ free hcheck
      obtain ⟨k₂, -, -⟩ := Cases.goTo_sound (M := Page.M p) knows₂ free hcheck
      obtain ⟨-, hknown, hunknown⟩ := Cases.goTo_same (M := Page.M p) knows₁ free hcheck hu
      rw [← hknown] at k₂
      have at₁ := is₁.agree closed₁ silent₁ (goTo_agree new₁ F₁ (knownIn p x.unknowns)) (Cases.goTo_addr (M := Page.M p) cases F₁ _).symm
      have at₂ := is₂.agree closed₂ silent₂ (goTo_agree new₂ F₂ (knownIn p x.unknowns)) (Cases.goTo_addr (M := Page.M p) cases F₂ _).symm
      generalize (cases.goTo (M := Page.M p) F₁ (knownIn p x.unknowns)).known = K at k₁ k₂ closed hleaf
      generalize (cases.goTo (M := Page.M p) F₁ (knownIn p x.unknowns)).leaf = turn at hleaf
      obtain ⟨y, w₁, v₁, hy, hw₁, hv₁, said, lands₁, lands₂, hv⟩ := arrives_spec hleaf
      obtain ⟨f', c', w', G₁, hf', hc', hcw, hG₁, hGK₁, under₁⟩ := at₁.goes k₁ closed hw₁ (he _)
      obtain ⟨g', d', v', G₂, hg', hd', hdv, hG₂, hGK₂, under₂⟩ := at₂.goes k₂ closed hv₁ (he _)
      obtain rfl : f = f' := by rw [hf] at hf'; cases hf'; rfl
      obtain rfl : g = g' := by rw [hg] at hg'; cases hg'; rfl
      obtain ⟨closed₁', closed₂', silent₁', silent₂', -⟩ := whole (h _ _ hy)
      have hG : G₁.unknown = G₂.unknown := hG₁.trans (hunknown.trans hG₂.symm)
      have hvalues := values_same (M := Page.M p) hGK₁ hG hv
      have p₂ := lands_sound lands₂ closed₂' silent₂' hGK₂ under₂
      rw [← said, ← hG] at p₂
      exact .inr ⟨c', d', hc', hd', w', v', hcw, hdv, _, y, _, _, hy, lands_sound lands₁ closed₁' silent₁' hGK₁ under₁, Eq.symm hvalues ▸ p₂⟩
    · exact .inl ⟨no₁ ch e (he _) hm, no₂ ch e (he _) hm⟩

/-! ## The first state -/

/-- What the page has logged, if it waits in the state `a` with `xs` for its unknowns, and its cells are where the table says. -/
def starts (t : Exact.Table) (us : List (Nat × Shape)) (xs : Values) (a : W.State) (c : W.Conf) : Option (List Entry) :=
  let τ : EcmaEngine.Store := c.store
  let frames : List (Frame sorts) := c.frames
  if h : t.goesBack τ.size = true then
    let F := t.filling τ.size h (unknowns p us xs)
    match decide (t.to.size = a.store.size) && Exact.storeFits F a.store τ && decide (frames = a.frames.map F.frame) && decide (c.context = a.context.map F.addr) &&
        decide (c.agent = F.addr a.agent) && Knowledge.valuesFit (M := Page.M p) Knowledge.nothing us xs with
    | true => W.begins a.agent F a.host c.host c.steps
    | false => none
  else none

theorem starts_sound {t : Exact.Table} {us : List (Nat × Shape)} {xs : Values} {a : W.State} {c : W.Conf} {es : List Entry} (h : starts t us xs a c = some es) :
    Placed us es xs a c := by
  unfold starts at h
  simp only at h
  split at h
  case isFalse => cases h
  next hb =>
  split at h
  case h_2 => cases h
  next hc =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hs, hf⟩, hr⟩, hx⟩, ha⟩, hv⟩ := hc
  exact ⟨valuesFit_nothing (M := Page.M p) hv, t.filling _ hb (unknowns p us xs), rfl,
    { frames := hr, context := hx, agent := ha, store := Exact.storeFits_spec hs hb hf, host := W.begins_sound h }⟩

/-! ## The check -/

variable (W) in
/-- What shows that two scripts behave the same: the states of the page with either, which of them comes first, where its cells are then, and what its unknowns are then. -/
structure Certificate where
  places : Array W.Place
  first : Nat
  tableOne : Exact.Table
  tableTwo : Exact.Table
  values : Values

variable (W) in
/-- Where a page first waits for its visitor. Here every step counts, also one without a proof. -/
def comesTo : (budget : Nat) → W.Conf → Option W.Conf
  | 0, _ => none
  | n + 1, c => match step W.page.P W.page.H c with
    | .next c' => comesTo n c'
    | .needs _ _ => some c
    | .done _ _ => none
    | .stop _ _ => none

theorem comesTo_sound : ∀ {n : Nat} {c w : W.Conf}, W.comesTo n c = some w → Comes W.page.P W.page.H c w
  | 0, _, _, h => by cases h
  | n + 1, c, w, h => by
    unfold comesTo at h
    split at h
    · next hc => exact .next hc (comesTo_sound h)
    · cases h; exact .here
    · cases h
    · cases h

variable (W) in
/-- Whether two pages that wait are in the first state and have logged the same, and each event leads from a state to a state. -/
def verify (budget : Nat) (w v : W.Conf) (cert : W.Certificate) : Bool :=
  match cert.places[cert.first]? with
  | some x => match starts cert.tableOne x.unknowns cert.values x.one w, starts cert.tableTwo x.unknowns cert.values x.two v with
    | some es, some es' => decide (es = es') && cert.places.all (turns budget cert.places)
    | _, _ => false
  | none => false

/-- spec 010 FR7, spec 030 FR13: two pages can stand for each other when a certificate fits where they wait for the first time, whatever the visitor does then and however often. -/
theorem verify_sound {budget : Nat} {c d w v : W.Conf} {cert : W.Certificate} (hw : Comes W.page.P W.page.H c w) (hv : Comes W.page.P W.page.H d v)
    (h : W.verify budget w v cert = true) : W.page.Interchangeable c d := by
  unfold verify at h
  split at h
  case h_2 => cases h
  next x hx =>
  split at h
  case h_2 => cases h
  next es es' h₁ h₂ =>
  rw [Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true_iff_forall_mem] at h
  obtain ⟨rfl, all⟩ := h
  exact ((turns_sound fun i y hy => all y (Array.mem_of_getElem? hy)).together (c := c) (d := d)
    ⟨w, v, hw, hv, _, x, es, cert.values, hx, starts_sound h₁, starts_sound h₂⟩).interchangeable

end Watch

end Minify
