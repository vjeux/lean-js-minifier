import Facts.Web.Interfaces
import Facts.Within
import Web.Ops

/-!
# The state of a page, and its operations, with unknowns

The host of a page keeps the tasks and microtasks that wait, the steps that run in parallel, the clock, and the cause of each (`Web.State`). In the closures and Records that
wait can be unknowns, and addresses of cells that are elsewhere in the real page. `PageFilled` says that one state is another one with all that filled in. lean-web's own
operations keep it so: none of them looks into what waits, so each stands for itself in a run with unknowns (spec 020 FR8).

What a page has to do with the world is set apart (`Outside`): what it logged, whose entries have the number of the step they come from, and what the scenario still allows.
Most operations leave that as it is, and then whatever a proof says of it stays true.
-/

namespace Facts

open Ecma Ecma.Machine

variable {M : Model} {F G : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store}

/-! ## The state -/

/-- What a page has to do with the world: what was logged, the events and answers that the scenario still has, and the page that is opened. -/
structure Outside where
  effects : List Host.EffectEntry
  errors : List Host.ErrorReport
  events : List (Host.UserEvent × Nat)
  server : List Web.Route
  page : Web.PageSource

def outside (s : Web.State M) : Outside := ⟨s.ledger.effects, s.ledger.errors, s.events, s.server, s.page⟩

namespace Filling

variable (F : Filling M.toSorts)

/-- Work that waits, with its unknowns filled in. -/
def work (w : Web.Work M) : Web.Work M := { w with item := F.val w.item }

def task (t : Web.Task M) : Web.Task M := { t with item := F.val t.item }

def parallel (p : Web.Parallel M) : Web.Parallel M := { p with item := F.val p.item }

/-- What an agent has of WebAssembly: the closures that it calls, and where the Data Blocks are. -/
def assembly (a : Web.Assembly M) : Web.Assembly M :=
  { a with hosts := ⟨a.hosts.toList.map F.val⟩, blocks := a.blocks.map fun p => (p.1, F.addr p.2), lengths := a.lengths.map fun p => (p.1, F.addr p.2) }

end Filling

/-- The state `t` of a page is `s` with its unknowns filled in, and with its addresses where the cells really are. `O` says what there is outside. -/
structure PageFilled (F : Filling M.toSorts) (O : Outside → Outside → Prop) (s t : Web.State M) : Prop where
  outside : O (outside s) (outside t)
  causes : t.ledger.causes = s.ledger.causes
  current : t.ledger.current = s.ledger.current
  tasks : t.tasks = s.tasks.map F.task
  microtasks : t.microtasks = s.microtasks.map F.work
  parallel : t.parallel = s.parallel.map F.parallel
  clock : t.clock = s.clock
  made : t.made = s.made
  turn : t.turn = s.turn
  returning : t.returning = s.returning
  resume : t.resume = s.resume
  document : t.document = s.document.map F.addr
  registered : t.registered = s.registered
  assembly : t.assembly = F.assembly s.assembly

/-- A state of a page with its unknowns filled in, where `o` is outside. -/
def Filling.page (F : Filling M.toSorts) (s : Web.State M) (o : Outside) : Web.State M where
  ledger := { causes := s.ledger.causes, current := s.ledger.current, effects := o.effects, errors := o.errors }
  tasks := s.tasks.map F.task
  microtasks := s.microtasks.map F.work
  parallel := s.parallel.map F.parallel
  clock := s.clock
  made := s.made
  turn := s.turn
  returning := s.returning
  resume := s.resume
  page := o.page
  document := s.document.map F.addr
  events := o.events
  server := o.server
  registered := s.registered
  assembly := F.assembly s.assembly

theorem PageFilled.eq {O : Outside → Outside → Prop} {s t : Web.State M} (hh : PageFilled F O s t) : t = F.page s (Facts.outside t) := by
  obtain ⟨⟨causes, current, effects, errors⟩, tasks, microtasks, parallel, clock, made, turn, returning, resume, page, document, events, server, registered, assembly⟩ := t
  obtain ⟨-, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃⟩ := hh
  simp only at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃
  subst h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃
  rfl

/-- What two states of a page have to do with each other is said for that one, too. -/
theorem PageFilled.to_page {O : Outside → Outside → Prop} {s t : Web.State M} (hh : PageFilled F O s t) : ∃ o, t = F.page s o ∧ PageFilled F O s (F.page s o) :=
  ⟨_, hh.eq, hh.eq ▸ hh⟩

/-! ### Other fillings -/

/-- Whether each address in what an agent has of WebAssembly is below `n`. -/
def Knowledge.withinAssembly (K : Knowledge M.toSorts) (n : Nat) (a : Web.Assembly M) : Bool :=
  K.withins n a.hosts.toList && a.blocks.all (fun p => Nat.blt p.2 n) && a.lengths.all (fun p => Nat.blt p.2 n)

/-- Whether each address in the state of a page is below `n`, but for the unknowns. -/
def Knowledge.withinPage (K : Knowledge M.toSorts) (n : Nat) (s : Web.State M) : Bool :=
  s.tasks.all (fun t => K.within n t.item) && s.microtasks.all (fun t => K.within n t.item) && s.parallel.all (fun p => K.within n p.item) &&
    (match s.document with | some r => Nat.blt r n | none => true) && K.withinAssembly n s.assembly

theorem addrs_agree {n : Nat} {α : Type} (hA : Agree K n F G) {ps : List (α × Ref)} (hp : ps.all (fun p => Nat.blt p.2 n) = true) :
    (ps.map fun p => (p.1, F.addr p.2)) = ps.map fun p => (p.1, G.addr p.2) :=
  List.map_congr_left fun p hm => by rw [hA.addr p.2 (by simpa only [Nat.blt_eq] using List.all_eq_true.1 hp p hm)]

/-- Another filling that says the same of the addresses and the unknowns in the state of a page does as well. -/
theorem PageFilled.agree {O : Outside → Outside → Prop} {s t : Web.State M} {n : Nat} (hh : PageFilled F O s t) (hA : Agree K n F G) (hw : K.withinPage n s = true) :
    PageFilled G O s t := by
  simp only [Knowledge.withinPage, Knowledge.withinAssembly, Bool.and_eq_true] at hw
  obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, ⟨h₅, h₆⟩, h₇⟩ := hw
  refine { hh with tasks := ?_, microtasks := ?_, parallel := ?_, document := ?_, assembly := ?_ }
  · rw [hh.tasks]
    exact List.map_congr_left fun t hm => by simp only [Filling.task, hA.val (List.all_eq_true.1 h₁ t hm)]
  · rw [hh.microtasks]
    exact List.map_congr_left fun t hm => by simp only [Filling.work, hA.val (List.all_eq_true.1 h₂ t hm)]
  · rw [hh.parallel]
    exact List.map_congr_left fun p hm => by simp only [Filling.parallel, hA.val (List.all_eq_true.1 h₃ p hm)]
  · rw [hh.document]
    revert h₄
    cases s.document with
    | none => intro _; rfl
    | some r => intro h₄; exact congrArg some (hA.addr r (by simpa only [Nat.blt_eq] using h₄))
  · rw [hh.assembly]
    simp only [Filling.assembly, hA.map h₅, addrs_agree hA h₆, addrs_agree hA h₇]

/-! ## Microtasks -/

theorem map_snoc {α β : Type} (f : α → β) (l : List α) (a : α) : l.map f ++ [f a] = (l ++ [a]).map f := by rw [List.map_append]; rfl

section
variable {O : Outside → Outside → Prop} {s t : Web.State M} {to : Host.Choice → Host.Choice → Prop} (hR : R σ τ) (hh : PageFilled F O s t) (k k' : Nat)
include hR hh

theorem enqueueAMicrotask_alike (task : Value M) :
    AnswersAlike to F R (PageFilled F O) (Web.enqueueAMicrotask task k σ s) (Web.enqueueAMicrotask (F.val task) k' τ t) := by
  obtain ⟨o, rfl, hh⟩ := hh.to_page
  obtain ⟨ledger, tasks, microtasks, parallel, clock, made, turn, returning, resume, page, document, events, server, registered, assembly⟩ := s
  cases turn with
  | nothing => exact .value (v := .enum _) hR { hh with microtasks := map_snoc F.work microtasks ⟨task, ledger.current⟩ }
  | _ => exact .stop

theorem hasAMicrotask_alike : AnswersAlike to F R (PageFilled F O) (Web.hasAMicrotask k σ s) (Web.hasAMicrotask k' τ t) := by
  obtain ⟨o, rfl, hh⟩ := hh.to_page
  obtain ⟨ledger, tasks, microtasks, parallel, clock, made, turn, returning, resume, page, document, events, server, registered, assembly⟩ := s
  cases microtasks with
  | cons w ws => exact .value (v := .bool true) hR hh
  | nil => cases resume with
    | none => exact .value (v := .bool false) hR hh
    | some c => exact .value (v := .bool false) hR { hh with current := rfl, resume := rfl }

theorem dequeueAMicrotask_alike : AnswersAlike to F R (PageFilled F O) (Web.dequeueAMicrotask k σ s) (Web.dequeueAMicrotask k' τ t) := by
  obtain ⟨o, rfl, hh⟩ := hh.to_page
  obtain ⟨ledger, tasks, microtasks, parallel, clock, made, turn, returning, resume, page, document, events, server, registered, assembly⟩ := s
  cases microtasks with
  | nil => exact .stop
  | cons w ws => exact .value hR { hh with microtasks := rfl, causes := rfl, current := rfl, resume := rfl }

/-! ## The clock, and values that nobody has yet -/

theorem unsafeSharedCurrentTime_alike : AnswersAlike to F R (PageFilled F O) (Web.unsafeSharedCurrentTime k σ s) (Web.unsafeSharedCurrentTime k' τ t) := by
  unfold Web.unsafeSharedCurrentTime
  rw [hh.clock]
  exact .value (v := .math _) hR hh

theorem newUniqueInternalValue_alike : AnswersAlike to F R (PageFilled F O) (Web.newUniqueInternalValue k σ s) (Web.newUniqueInternalValue k' τ t) := by
  unfold Web.newUniqueInternalValue
  obtain ⟨o, rfl, hh⟩ := hh.to_page
  exact .value (v := .math _) hR { hh with made := rfl }

/-! ## Causes -/

theorem leaveTheCause_alike : AnswersAlike to F R (PageFilled F O) (Web.leaveTheCause k σ s) (Web.leaveTheCause k' τ t) := by
  obtain ⟨o, rfl, hh⟩ := hh.to_page
  obtain ⟨ledger, tasks, microtasks, parallel, clock, made, turn, returning, resume, page, document, events, server, registered, assembly⟩ := s
  cases returning with
  | nil => exact .stop
  | cons c cs => exact .value (v := .enum _) hR { hh with returning := rfl, current := rfl }

theorem keepTheCause_alike (h : Fills M F R) (x : Value M) :
    AnswersAlike to F R (PageFilled F O) (Web.keepTheCause x k σ s) (Web.keepTheCause (F.val x) k' τ t) := by
  have kept (r : Ref) : R (M.setField σ r Web.kept (Host.Jobs.causeValue s.ledger.current)) (M.setField τ (F.addr r) Web.kept (Host.Jobs.causeValue t.ledger.current)) := by
    rw [hh.current]; exact h.setField r Web.kept (Host.Jobs.causeValue s.ledger.current) hR
  cases x with
  | record r => exact .value (v := .record r) (kept r) hh
  | obj r => exact .value (v := .obj r) (kept r) hh
  | _ => exact .stop

end

theorem cause?_val {v : Value M} {c : Host.CauseId} (hc : Host.Jobs.cause? v = some c) : Host.Jobs.cause? (F.val v) = some c := by
  unfold Host.Jobs.cause? at hc
  split at hc
  · exact hc
  · cases hc

/-- The cause that a value keeps is the same one in the real page. -/
theorem keptBy_sound (h : Fills M F R) (hR : R σ τ) (s : Web.State M) (o : Outside) {x : Value M} {c : { c : Host.CauseId // c < s.ledger.causes.next }}
    (hc : Web.keptBy σ s x = some c) : Web.keptBy τ (F.page s o) (F.val x) = some c := by
  have same (r : Ref) (hc : Web.keptBy σ s (.record r) = some c) : Web.keptBy τ (F.page s o) (.record (F.addr r)) = some c := by
    unfold Web.keptBy at hc ⊢
    cases hv : Host.Jobs.cause? (M.field σ r Web.kept) with
    | none => simp only [hv] at hc; cases hc
    | some n =>
      simp only [hv] at hc
      simp only [h.field r _ hR, cause?_val hv]
      exact hc
  cases x with
  | record r => exact same r hc
  | obj r => exact same r hc
  | _ => cases hc

theorem keptByAll_sound (h : Fills M F R) (hR : R σ τ) (s : Web.State M) (o : Outside) : ∀ {xs : List (Value M)} {cs : List { c : Host.CauseId // c < s.ledger.causes.next }},
    Web.keptByAll σ s xs = some cs → Web.keptByAll τ (F.page s o) (xs.map F.val) = some cs
  | [], cs, hc => hc
  | x :: xs, cs, hc => by
    unfold Web.keptByAll at hc
    rw [List.map_cons]
    unfold Web.keptByAll
    split at hc
    · next d ds hd hds =>
      rw [keptBy_sound h hR s o hd, keptByAll_sound h hR s o hds]
      exact hc
    · cases hc

section
variable {O : Outside → Outside → Prop} {s t : Web.State M} {to : Host.Choice → Host.Choice → Prop} (h : Fills M F R) (hR : R σ τ) (hh : PageFilled F O s t) (k k' : Nat)
include h hR hh

theorem enterTheCause_alike (x : Value M) : AnswersAlike to F R (PageFilled F O) (Web.enterTheCause x k σ s) (Web.enterTheCause (F.val x) k' τ t) := by
  obtain ⟨o, rfl, hh⟩ := hh.to_page
  unfold Web.enterTheCause
  cases hc : Web.keptBy σ s x with
  | none => exact .stop
  | some c =>
    obtain ⟨c, hlt⟩ := c
    have origin : Web.enterTheCause.origin τ (F.val x) = Web.enterTheCause.origin σ x := by
      cases x with
      | record r => simp only [Filling.val, Web.enterTheCause.origin, h.kind r hR]
      | obj r => rfl
      | _ => cases hc
    have same : (F.page s o).ledger.causes.isCausedBy (F.page s o).ledger.current c = s.ledger.causes.isCausedBy s.ledger.current c := rfl
    rw [keptBy_sound h hR s o hc, origin]
    simp only [same]
    cases s.ledger.causes.isCausedBy s.ledger.current c with
    | true => exact .value (v := .enum _) hR { hh with returning := rfl }
    | false => exact .value (v := .enum _) hR { hh with returning := rfl, causes := rfl, current := rfl }

theorem enterTheCauses_alike (list : Ref) : AnswersAlike to F R (PageFilled F O) (Web.enterTheCauses list k σ s) (Web.enterTheCauses (F.addr list) k' τ t) := by
  obtain ⟨o, rfl, hh⟩ := hh.to_page
  unfold Web.enterTheCauses
  rw [h.elems list hR]
  cases hc : Web.keptByAll σ s (M.elems σ list) with
  | none => exact .stop
  | some cs =>
    rw [keptByAll_sound h hR s o hc]
    cases cs with
    | nil => exact .value (v := .enum _) hR { hh with returning := rfl }
    | cons c cs => exact .value (v := .enum _) hR { hh with returning := rfl, causes := rfl, current := rfl }

end

end Facts
