import EcmaEngine.Returns
import Facts.Table
import Facts.Zones
import Minify.Run.ClickHost
import Minify.Run.ClickSteps
import Minify.Run.Together

/-!
# Any number of clicks

A certificate lists the states of a page with a button: small copies of what two scripts have in memory when they wait for the visitor. A state can have unknowns in it: "the
count is some Number" is one state, and it stands for the page after any number of clicks. In each state, one click leads both scripts to the next state of the list, and both
show the same on the way, whatever the unknowns are. `verify` checks that by running one click from each state. Then the two scripts show the same after any number of clicks
(`verify_sound`). Who made the certificate doesn't matter (spec 001 FR5, spec 030 FR13).
-/

namespace Minify

open Ecma Ecma.Machine EcmaEngine Facts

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

/-- The program of the page. It is made once, and given to what runs it. -/
abbrev Prog := Machine.Program

/-- What the page runs. -/
abbrev Conf := Config (Page.M p) (hostOps (Page.M p))

/-- What is run instead, with unknowns. -/
abbrev Small (K : Knowledge sorts) := Config (Page.M p) (unknownHost (Page.M p) K)

/-- A state of a page that waits. -/
structure State where
  frames : List (Frame sorts)
  context : List Ref
  agent : Ref
  store : EcmaEngine.Store
  causes : Host.Causes
  current : Host.CauseId

/-- The values of some unknowns. -/
abbrev Values := List (LanguageValue sorts)

instance (p : EcmaEngine.Profile) : DecidableEq (Value (Page.M p)) := inferInstanceAs (DecidableEq (Val sorts))

variable {p}

/-- A state as what is run with unknowns, before anything was logged. -/
def State.small (a : State) (K : Knowledge sorts) : Small p K := ⟨a.frames, a.context, a.agent, a.store, { causes := a.causes, current := a.current }, 0⟩

/-- Whether all addresses in a state are those of cells that it has. -/
def State.closed (a : State) (K : Knowledge sorts) : Bool :=
  Exact.withinStore K a.store.size a.store && a.frames.all (K.withinFrame a.store.size) && a.context.all (fun r => Nat.blt r a.store.size) && Nat.blt a.agent a.store.size

variable (p) in
/-- What is known in a state: the shapes of its unknowns. -/
def knownIn (us : List (Nat × Shape)) : Knowledge sorts := Knowledge.free (M := Page.M p) us

variable (p) in
/-- The same with some terms, when they fit. -/
def knownWith (us : List (Nat × Shape)) (ts : List (Term sorts)) : Option (Knowledge sorts) := (Knowledge.free (M := Page.M p) us).withTerms ts

variable (p) in
/-- The filling with the values of the terms. -/
def withTerms (F : Filling sorts) (ts : List (Term sorts)) : Filling sorts := Filling.withTerms (M := Page.M p) F ts

variable (p) in
/-- What the unknowns of a state are. -/
def unknowns (us : List (Nat × Shape)) (xs : Values) : Ref → Option (LanguageValue sorts) := unknownOf (M := Page.M p) us xs

/-- The configuration `c` is the state `a`, with `F` for its unknowns and its addresses. -/
structure Is (F : Filling sorts) (a : State) (c : Conf p) : Prop where
  frames : c.frames = a.frames.map F.frame
  context : c.context = a.context.map F.addr
  agent : c.agent = F.addr a.agent
  store : Exact.Filled F a.store c.store
  causes : c.host.ledger.causes = a.causes
  current : c.host.ledger.current = a.current
  quiet : Quiet c.host

/-- A page in the state `a`, where the unknowns `us` are `xs`. It has logged `es` until now. -/
structure Placed (us : List (Nat × Shape)) (es : List Entry) (xs : Values) (a : State) (c : Conf p) : Prop where
  fit : Fit (M := Page.M p) us xs
  logged : Logged c.host.ledger c.steps es
  is : ∃ F : Filling sorts, F.unknown = unknowns p us xs ∧ Is F a c

/-- The same state under a filling that says the same of it. -/
theorem Is.agree {K : Knowledge sorts} {F G : Filling sorts} {a : State} {c : Conf p} (h : Is F a c) (ha : a.closed K = true) (hA : Agree K a.store.size F G)
    (hs : F.addr = G.addr) : Is G a c := by
  simp only [State.closed, Bool.and_eq_true] at ha
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := ha
  exact { h with
    frames := h.frames.trans (hA.frames h₂)
    context := h.context.trans (Exact.context_agree hA h₃)
    agent := h.agent.trans (hA.addr _ (by simpa only [Nat.blt_eq] using h₄))
    store := h.store.agree hA hs h₁ }

/-! ## One click -/

/-- The summaries that the page's run uses. -/
def summaries (p : EcmaEngine.Profile) : List (Summary (Page.M p)) := [.sum, .text, .less, .lessThan, .truth]

theorem summaries_right (hp : p ∈ Page.browsers) : ∀ s ∈ summaries p, s.Right (program p).plain := by
  intro s hs
  simp only [summaries, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact Summary.sum_right (has_numbers p)
  · exact Summary.text_right (has_numbers p) (has_room p hp)
  · exact Summary.less_right (has_numbers p)
  · exact Summary.lessThan_right (has_numbers p)
  · exact Summary.truth_right (has_steps p)

/-- What this host keeps has no addresses that a run goes by. -/
def noAddresses (K : Knowledge sorts) : Nat → (unknownHost (Page.M p) K).State → Bool := fun _ _ => true

/-- The state after one click and all that follows, with the unknowns that it has computed. -/
def clicked (P : Prog) (budget : Nat) (K : Knowledge sorts) (a : State) : Option (Small p K) :=
  match Knowledge.step (M := Page.M p) K P (unknownHost (Page.M p) K) (a.small K) with
  | .needs _ f => match f true, f false with
    | some c, none => Exact.follow (answers := Intl.Zones.answers p) K (summaries p) P (unknownHost (Page.M p) K) (noAddresses K) budget c
    | _, _ => none
  | _ => none

/-- `Exact.follow_sound`, for this page. -/
theorem follows {P : Prog} (hP : ∀ s ∈ summaries p, s.Right P) {K : Knowledge sorts} (closed : Knowledge.Closed (M := Page.M p) K) {es : List Entry}
    (hH : ∀ F : Filling sorts, Filling.Knows (M := Page.M p) F K →
      HostGoes (unknownHost (Page.M p) K) (hostOps (Page.M p)) (fun _ _ => standsFor) F (Exact.Filled F) (HostUnder es F.unknown))
    {budget : Nat} {c w : Small p K} (h : Exact.follow (answers := Intl.Zones.answers p) K (summaries p) P (unknownHost (Page.M p) K) (noAddresses K) budget c = some w)
    {F : Filling sorts} (hF : Filling.Knows (M := Page.M p) F K) {d : Conf p}
    (hu : Under (M := Page.M p) (H := unknownHost (Page.M p) K) (H' := hostOps (Page.M p)) F (Exact.Filled F) (HostUnder es F.unknown) c d) :
    ∃ w' G, Comes P (hostOps (Page.M p)) d w' ∧ G.unknown = F.unknown ∧ Filling.Knows (M := Page.M p) G K ∧
      Under (M := Page.M p) (H := unknownHost (Page.M p) K) (H' := hostOps (Page.M p)) G (Exact.Filled G) (HostUnder es G.unknown) w w' ∧
      ∃ x f, Knowledge.step (M := Page.M p) K P (unknownHost (Page.M p) K) w = .needs x f :=
  let HR : Filling sorts → Nat → Nat → (unknownHost (Page.M p) K).State → (hostOps (Page.M p)).State → Prop := fun F => HostUnder (M := Page.M p) es F.unknown
  Exact.follow_sound (answers := Intl.Zones.answers p) (to := fun _ _ _ => standsFor) (HR := HR) hP (fun F => HostUnder.lasts (M := Page.M p) es F.unknown)
    (fun _ hu _ h => show HostUnder (M := Page.M p) es _ _ _ _ _ from hu ▸ h) closed hH h hF hu

/-- Whether the terms are new to a state: their Symbols are none of its unknowns, and no cell of it is there. -/
def newTo (us : List (Nat × Shape)) (ts : List (Term sorts)) (a : State) : Bool :=
  ts.all fun t => us.all (fun u => !Nat.beq u.1 t.ref) && Nat.ble a.store.size t.ref

/-- The values of the terms come beside what a state has. -/
theorem terms_agree {us : List (Nat × Shape)} {ts : List (Term sorts)} {a : State} (hn : newTo us ts a = true) (F : Filling sorts) :
    Agree (knownIn p us) a.store.size F (withTerms p F ts) where
  addr r _ := congrFun (withTerms_addr (M := Page.M p) ts F).symm r
  sym r hr := by
    have hu : (withTerms p F ts).unknown r = F.unknown r := withTerms_unknown (M := Page.M p) ts F fun t ht e => by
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
    cases h : F.unknown r with
    | some w => rw [F.val_sym_unknown h, (withTerms p F ts).val_sym_unknown (r := r) (hu.trans h)]
    | none =>
      rw [F.val_sym h, (withTerms p F ts).val_sym (r := r) (hu.trans h)]
      exact congrArg Val.sym (congrFun (withTerms_addr (M := Page.M p) ts F).symm r)

/-- One click on any page in the state `a` leads to a page that is what the run with unknowns gives, with values in their place, and nothing else can happen there. -/
theorem clicked_sound {P : Prog} (hP : ∀ s ∈ summaries p, s.Right P) {budget : Nat} {us : List (Nat × Shape)} {ts : List (Term sorts)} {K : Knowledge sorts}
    (hK : knownWith p us ts = some K) {a : State} (ha : a.closed (knownIn p us) = true) (hn : newTo us ts a = true) {w : Small p K} (h : clicked P budget K a = some w)
    {c : Conf p} {es : List Entry} {xs : Values} (hc : Placed us es xs a c) :
    ∃ f, step P (hostOps (Page.M p)) c = .needs c f ∧ (∀ ch, ch ≠ click → f ch = none) ∧ ∃ c' w' F G, f click = some c' ∧ Comes P (hostOps (Page.M p)) c' w' ∧
      F.unknown = unknowns p us xs ∧ G.unknown = (withTerms p F ts).unknown ∧ Filling.Knows (M := Page.M p) G K ∧
      Under (M := Page.M p) (H := unknownHost (Page.M p) K) (H' := hostOps (Page.M p)) G (Exact.Filled G) (HostUnder es G.unknown) w w' := by
  obtain ⟨fit, logged, F, hu, is⟩ := hc
  obtain ⟨hF', closed⟩ := Filling.Knows.withTerms (M := Page.M p) (free_knows (M := Page.M p) hu fit) (free_closed us) hK
  have is := is.agree ha (terms_agree hn F) (withTerms_addr (M := Page.M p) ts F).symm
  have hu' : Under (M := Page.M p) (H := unknownHost (Page.M p) K) (H' := hostOps (Page.M p)) (withTerms p F ts) (Exact.Filled (withTerms p F ts))
      (HostUnder es (withTerms p F ts).unknown) (a.small K) c :=
    ⟨is.frames, is.context, is.agent, is.store, ⟨by rw [show (a.small K : Small p K).host.log = [] from rfl, List.map_nil, List.append_nil]; exact logged, is.causes, is.current, is.quiet⟩⟩
  have hH (F : Filling sorts) (hF : Filling.Knows (M := Page.M p) F K) :
      HostGoes (unknownHost (Page.M p) K) (hostOps (Page.M p)) (fun _ _ => standsFor) F (Exact.Filled F) (HostUnder es F.unknown) := host_goes (Exact.fills p _ F) hF es
  unfold clicked at h
  split at h
  case h_2 => cases h
  next x f hneed =>
  split at h
  case h_2 => cases h
  next c₁ h₁ h₂ =>
  let HR : Filling sorts → Nat → Nat → (unknownHost (Page.M p) K).State → (hostOps (Page.M p)).State → Prop := fun F => HostUnder (M := Page.M p) es F.unknown
  obtain ⟨f', hf', each⟩ := Exact.waits_under (answers := Intl.Zones.answers p) (to := fun _ _ _ => standsFor) (HR := HR) hF' (hH _ hF')
    (HostUnder.lasts (M := Page.M p) es (withTerms p F ts).unknown) hneed hu'
  refine ⟨f', hf', fun ch hne => ?_, ?_⟩
  · have hb : isClick ch = false := by
      cases hb : isClick ch with
      | true => exact absurd ((isClick_iff ch).1 hb) hne
      | false => rfl
    rcases each ch _ rfl with ⟨_, h⟩ | ⟨c, d, h, _, _⟩
    · exact h
    · rw [hb, h₂] at h; cases h
  · rcases each click _ rfl with ⟨h', _⟩ | ⟨c₂, d, h', hd, hud⟩
    · rw [show isClick click = true from rfl, h₁] at h'; cases h'
    · rw [show isClick click = true from rfl, h₁] at h'; cases h'
      obtain ⟨w', G, hw', hG, hGK, hw, _⟩ := follows hP closed hH h hF' hud
      exact ⟨d, w', F, G, hd, hw', hu, hG, hGK, hw⟩

/-! ## The next state -/

/-- Whether what a click led to is the state `b`, with its cells where the table says and `ys` for its unknowns. -/
def lands (K : Knowledge sorts) (t : Exact.Table) (us : List (Nat × Shape)) (ys : Values) (b : State) (w : Small p K) : Bool :=
  let τ : EcmaEngine.Store := w.store
  let frames : List (Frame sorts) := w.frames
  if h : t.goesBack τ.size = true then
    let F := t.filling τ.size h (unknowns p us ys)
    decide (t.to.size = b.store.size) && Exact.storeFits F b.store τ && decide (frames = b.frames.map F.frame) && decide (w.context = b.context.map F.addr) &&
      decide (w.agent = F.addr b.agent) && decide (w.host.causes = b.causes) && decide (w.host.current = b.current) && Knowledge.valuesFit (M := Page.M p) K us ys &&
      b.closed (knownIn p us) && (List.range b.store.size).all fun r => (K.shape (F.addr r)).isNone
  else false

theorem lands_sound {K : Knowledge sorts} {t : Exact.Table} {us : List (Nat × Shape)} {ys : Values} {b : State} {w : Small p K} (h : lands K t us ys b w = true)
    {G : Filling sorts} (hG : Filling.Knows (M := Page.M p) G K) {es : List Entry} {w' : Conf p}
    (hu : Under (M := Page.M p) (H := unknownHost (Page.M p) K) (H' := hostOps (Page.M p)) G (Exact.Filled G) (HostUnder es G.unknown) w w') :
    Placed us (es ++ w.host.log.map (Said.entry (M := Page.M p) G.unknown)) (ys.map G.lang) b w' := by
  unfold lands at h
  simp only at h
  split at h
  case isFalse => cases h
  next hb =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, hf⟩, hr⟩, hx⟩, ha⟩, hc⟩, hcu⟩, hv⟩, hcl⟩, hno⟩ := h
  have fit := valuesFit_sound (M := Page.M p) hG hv
  refine ⟨fit, hu.host.logged, ?_⟩
  generalize hF : t.filling _ hb (unknowns p us ys) = F at hf hr hx ha hno
  have hFu : F.unknown = unknowns p us ys := by rw [← hF]; rfl
  have filled : Exact.Filled F b.store w.store := by subst hF; exact Exact.storeFits_spec hs hb hf
  -- the same addresses, and for the unknowns of the state what they are
  let N : Filling sorts := { addr := (G.comp F).addr, addr_inj := (G.comp F).addr_inj, unknown := unknowns p us (ys.map G.lang) }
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
  have is : Is (G.comp F) b w' := {
    frames := (hu.frames.trans (congrArg (List.map G.frame) hr)).trans ((List.map_map ..).trans (List.map_congr_left fun f _ => (Filling.comp_frame G F f).symm))
    context := (hu.context.trans (congrArg (List.map G.addr) hx)).trans (List.map_map ..)
    agent := hu.agent.trans (congrArg G.addr ha)
    store := filled.comp hu.store
    causes := hu.host.causes.trans hc
    current := hu.host.current.trans hcu
    quiet := hu.host.quiet }
  exact ⟨N, rfl, is.agree hcl ⟨fun _ _ => rfl, same⟩ rfl⟩

/-! ## The states of two scripts -/

/-- A state of the page with each of two scripts. `unknowns` are the values that are not known there, the same for both, and `terms` what a click computes of them. A click leads to
the state `next`, where `tableOne` and `tableTwo` say where its cells are then, and `values` what its unknowns are. -/
structure Place where
  unknowns : List (Nat × Shape)
  terms : List (Term sorts)
  one : State
  two : State
  next : Nat
  tableOne : Exact.Table
  tableTwo : Exact.Table
  values : Values

/-- Whether a click leads both scripts from a state to the next one, and both show the same on the way, whatever the unknowns are. -/
def turns (P : Prog) (budget : Nat) (places : Array Place) (x : Place) : Bool :=
  match knownWith p x.unknowns x.terms, places[x.next]? with
  | some K, some y => match clicked (p := p) P budget K x.one, clicked (p := p) P budget K x.two with
    | some w, some v => x.one.closed (knownIn p x.unknowns) && x.two.closed (knownIn p x.unknowns) && newTo x.unknowns x.terms x.one && newTo x.unknowns x.terms x.two &&
        decide (x.one.causes = x.two.causes) && decide (w.host.log = v.host.log) && lands K x.tableOne y.unknowns x.values y.one w && lands K x.tableTwo y.unknowns x.values y.two v
    | _, _ => false
  | _, _ => false

/-- Two pages in the same state of a certificate, with the same values for its unknowns, which have shown the same. -/
def Both (places : Array Place) (c d : Conf p) : Prop :=
  ∃ (i : Nat) (x : Place) (es : List Entry) (xs : Values), places[i]? = some x ∧ Placed x.unknowns es xs x.one c ∧ Placed x.unknowns es xs x.two d

/-- What a page shows that is in a state of a certificate. -/
theorem Placed.shown {us : List (Nat × Shape)} {es : List Entry} {xs : Values} {a : State} {c : Conf p} (h : Placed us es xs a c) :
    shown (Host.Observation.ofLedger c.host.ledger "" .completed) = view a.causes es := by
  obtain ⟨F, _, is⟩ := h.is
  rw [h.logged.shown, is.causes]

theorem turns_sound {P : Prog} (hP : ∀ s ∈ summaries p, s.Right P) {budget : Nat} {places : Array Place}
    (h : ∀ (i : Nat) (x : Place), places[i]? = some x → turns (p := p) P budget places x = true) {start : List Nat → Conf p} :
    ScriptRun.InStep { P, H := hostOps (Page.M p), start, observe := fun c => Host.Observation.ofLedger c.host.ledger "" .completed }
      fun c d => ∃ w v, Comes P (hostOps (Page.M p)) c w ∧ Comes P (hostOps (Page.M p)) d v ∧ Both places w v := by
  rintro c d ⟨w, v, hc, hd, i, x, es, xs, hi, hw, hv⟩
  have hx := h i x hi
  unfold turns at hx
  split at hx
  case h_2 => cases hx
  next K y hK hy =>
  split at hx
  case h_2 => cases hx
  next w₁ v₁ hw₁ hv₁ =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨c₁, c₂⟩, n₁⟩, n₂⟩, hs⟩, hl⟩, l₁⟩, l₂⟩ := hx
  obtain ⟨f, hf, no, c', w', F₁, G₁, hc', hcw, hF₁, hG₁, k₁, u₁⟩ := clicked_sound hP hK c₁ n₁ hw₁ hw
  obtain ⟨g, hg, no', d', v', F₂, G₂, hd', hdv, hF₂, hG₂, k₂, u₂⟩ := clicked_sound hP hK c₂ n₂ hv₁ hv
  -- both runs have the same values for the unknowns, and so for what they computed of them
  have hG : G₁.unknown = G₂.unknown := by
    rw [hG₁, hG₂]
    exact withTerms_same (M := Page.M p) (free_knows (M := Page.M p) hF₁ hw.fit) (free_closed _) hK (hF₁.trans hF₂.symm)
  have hv' : x.values.map G₁.lang = x.values.map G₂.lang := by
    have hvals : Knowledge.valuesFit (M := Page.M p) K y.unknowns x.values = true := by
      unfold lands at l₁
      simp only at l₁
      split at l₁
      · simp only [Bool.and_eq_true] at l₁; exact l₁.1.1.2
      · cases l₁
    exact values_same (M := Page.M p) k₁ hG hvals
  have p₁ := lands_sound l₁ k₁ u₁
  have p₂ : Placed y.unknowns (es ++ w₁.host.log.map (Said.entry (M := Page.M p) G₁.unknown)) (x.values.map G₁.lang) y.two v' := by
    have said : w₁.host.log.map (Said.entry (M := Page.M p) G₁.unknown) = v₁.host.log.map (Said.entry (M := Page.M p) G₂.unknown) :=
      (congrArg (List.map (Said.entry (M := Page.M p) G₁.unknown)) hl).trans (congrArg (fun u => v₁.host.log.map (Said.entry (M := Page.M p) u)) hG)
    have p₂ := lands_sound l₂ k₂ u₂
    exact said ▸ Eq.symm hv' ▸ p₂
  refine ⟨w, f, v, g, hc, hf, hd, hg, ?_, fun ch => ?_⟩
  · exact hw.shown.trans ((congrArg (view · es) hs).trans hv.shown.symm)
  · by_cases hch : ch = click
    · subst hch
      exact .inr ⟨c', d', hc', hd', w', v', hcw, hdv, x.next, y, _, _, hy, p₁, p₂⟩
    · exact .inl ⟨no ch hch, no' ch hch⟩

/-! ## The first state -/

def quiet {M : Model} (s : Host.Test.State M) : Bool := s.jobs.isEmpty && s.tasks.isEmpty && s.timers.isEmpty && s.waiting.lists.isEmpty

theorem quiet_spec {M : Model} {s : Host.Test.State M} (h : quiet s = true) : Quiet s := by
  simp only [quiet, Bool.and_eq_true, List.isEmpty_iff] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- What a page has logged that waits in the state `a`, when its unknowns are `xs`. -/
def begins (t : Exact.Table) (us : List (Nat × Shape)) (xs : Values) (a : State) (c : Conf p) : Option (List Entry) :=
  let τ : EcmaEngine.Store := c.store
  let frames : List (Frame sorts) := c.frames
  if h : t.goesBack τ.size = true then
    let F := t.filling τ.size h (unknowns p us xs)
    match decide (t.to.size = a.store.size) && Exact.storeFits F a.store τ && decide (frames = a.frames.map F.frame) && decide (c.context = a.context.map F.addr) &&
        decide (c.agent = F.addr a.agent) && decide (c.host.ledger.causes = a.causes) && decide (c.host.ledger.current = a.current) && quiet c.host &&
        Knowledge.valuesFit (M := Page.M p) Knowledge.nothing us xs with
    | true => logged? c.host.ledger c.steps
    | false => none
  else none

theorem begins_sound {t : Exact.Table} {us : List (Nat × Shape)} {xs : Values} {a : State} {c : Conf p} {es : List Entry} (h : begins t us xs a c = some es) :
    Placed us es xs a c := by
  unfold begins at h
  simp only at h
  split at h
  case isFalse => cases h
  next hb =>
  split at h
  case h_2 => cases h
  next hc =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hs, hf⟩, hr⟩, hx⟩, ha⟩, hca⟩, hcu⟩, hq⟩, hv⟩ := hc
  exact ⟨valuesFit_nothing (M := Page.M p) hv, logged?_spec h, t.filling _ hb (unknowns p us xs), rfl,
    { frames := hr, context := hx, agent := ha, store := Exact.storeFits_spec hs hb hf, causes := hca, current := hcu, quiet := quiet_spec hq }⟩

/-! ## The check -/

/-- What shows that two scripts behave the same: the states of the page with either, which of them comes first, where its cells are then, and what its unknowns are then. -/
structure Certificate where
  places : Array Place
  first : Nat
  tableOne : Exact.Table
  tableTwo : Exact.Table
  values : Values

/-- Where a page first waits for the visitor. Here every step counts, also one without a proof. -/
def comesTo (P : Prog) : (budget : Nat) → Conf p → Option (Conf p)
  | 0, _ => none
  | n + 1, c => match step P (hostOps (Page.M p)) c with
    | .next c' => comesTo P n c'
    | .needs _ _ => some c
    | .done _ _ => none
    | .stop _ _ => none

theorem comesTo_sound {P : Prog} : ∀ {n : Nat} {c w : Conf p}, comesTo P n c = some w → Comes P (hostOps (Page.M p)) c w
  | 0, _, _, h => by cases h
  | n + 1, c, w, h => by
    unfold comesTo at h
    split at h
    · next hc => exact .next hc (comesTo_sound h)
    · cases h; exact .here
    · cases h
    · cases h

/-- Whether both pages come to the first state and show the same on the way, and each click leads from a state to a state. -/
def verify (P : Prog) (budget : Nat) (c d : Conf p) (cert : Certificate) : Bool :=
  match cert.places[cert.first]?, comesTo P budget c, comesTo P budget d with
  | some x, some w, some v => match begins cert.tableOne x.unknowns cert.values x.one w, begins cert.tableTwo x.unknowns cert.values x.two v with
    | some es, some es' => decide (es = es') && cert.places.all (turns (p := p) P budget cert.places)
    | _, _ => false
  | _, _, _ => false

/-- spec 010 FR7, spec 030 FR13: two pages that a certificate fits can stand for each other, however often the visitor clicks. -/
theorem verify_sound {P : Prog} (hP : ∀ s ∈ summaries p, s.Right P) {budget : Nat} {start : List Nat → Conf p} {c d : Conf p} {cert : Certificate}
    (h : verify P budget c d cert = true) :
    ScriptRun.Interchangeable { P, H := hostOps (Page.M p), start, observe := fun c => Host.Observation.ofLedger c.host.ledger "" .completed } c d := by
  unfold verify at h
  split at h
  case h_2 => cases h
  next x w v hx hw hv =>
  split at h
  case h_2 => cases h
  next es es' h₁ h₂ =>
  rw [Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true_iff_forall_mem] at h
  obtain ⟨rfl, all⟩ := h
  exact ((turns_sound hP fun i y hy => all y (Array.mem_of_getElem? hy)).together (c := c) (d := d)
    ⟨w, v, comesTo_sound hw, comesTo_sound hv, _, x, es, cert.values, hx, begins_sound h₁, begins_sound h₂⟩).interchangeable

end

end Click

end Minify
