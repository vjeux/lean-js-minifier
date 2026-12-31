import Minify.Run.Click
import Minify.Run.Logged
import Minify.Unknown.Follow

/-!
# The host of the page with a button, under other addresses

What the operations do that a click goes through, from two states of the host that differ in what was logged before (spec 020 FR2). A click prints, asks
whether a job is left, reports what a listener threw, and in the end waits for the visitor again.
-/

namespace Minify.Click

open Ecma Ecma.Machine Host.Test

variable {M : Model} {F : Filling M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store}

/-- Nothing is left to do but to wait for the visitor. -/
structure Quiet (s : State M) : Prop where
  jobs : s.jobs = []
  tasks : s.tasks = []
  timers : s.timers = []
  lists : s.waiting.lists = []

/-- The second host has logged `es`, and then what the first has. Nothing waits in either. -/
structure HostUnder (es : List Entry) (k k' : Nat) (s t : State M) : Prop where
  logged : ∃ ms, Logged s.ledger k ms ∧ Logged t.ledger k' (es ++ ms)
  causes : t.ledger.causes = s.ledger.causes
  current : t.ledger.current = s.ledger.current
  one : Quiet s
  two : Quiet t

theorem HostUnder.lasts (es : List Entry) : Lasts (H := hostOps M) (HostUnder es) := by
  intro k k' s t h
  obtain ⟨ms, h₁, h₂⟩ := h.logged
  exact { h with logged := ⟨ms, h₁.later (Nat.le_succ _), h₂.later (Nat.le_succ _)⟩ }

/-- What one host has logged after another, and that after a third. -/
theorem HostUnder.comp {es es' : List Entry} {k k' k'' : Nat} {s t u : State M} (h : HostUnder es' k k' s t) (h' : HostUnder es k' k'' t u) :
    HostUnder (es ++ es') k k'' s u where
  logged := by
    obtain ⟨ms, h₁, h₂⟩ := h.logged
    obtain ⟨ms', h₁', h₂'⟩ := h'.logged
    obtain rfl : ms' = es' ++ ms := h₁'.unique.symm.trans h₂.unique
    exact ⟨ms, h₁, by rw [List.append_assoc]; exact h₂'⟩
  causes := h'.causes.trans h.causes
  current := h'.current.trans h.current
  one := h.one
  two := h'.two

/-! ## What an error says -/

theorem dataProperty_eq (h : Fills M F R) (hF : F.Pure) (hR : R σ τ) (key : M.Str) : ∀ (fuel : Nat) (o : Ref),
    dataProperty τ key fuel (F.addr o) = (dataProperty σ key fuel o).map F.val
  | 0, _ => rfl
  | n + 1, o => by
    have hp : M.prop τ (F.addr o) (.str key) = (M.prop σ o (.str key)).map F.property := h.prop o (.str key) hR
    simp only [dataProperty, hp, h.field o _ hR]
    cases M.prop σ o (.str key) with
    | some p => cases p <;> rfl
    | none =>
      simp only [Option.map_none]
      generalize M.field σ o n%"Prototype" = v
      cases v with
      | obj p => exact dataProperty_eq h hF hR key n p
      | sym r => rw [hF.sym]; rfl
      | _ => rfl

/-- A property that is a String, as text. -/
def textAt (σ : M.Store) (o : Ref) (key : Utf16) : String :=
  (match dataProperty σ (M.strLit key) 1000 o with
    | some (.str s) => some (textOf s)
    | _ => none).getD ""

/-- The name of the constructor. -/
def className (σ : M.Store) (o : Ref) : String :=
  match dataProperty σ (M.strLit u%"constructor") 1000 o with
  | some (.obj c) => textAt σ c u%"name"
  | _ => ""

theorem describe_obj (σ : M.Store) (o : Ref) : describe σ (.obj o) = (className σ o, textAt σ o u%"message") := rfl

theorem textAt_eq (h : Fills M F R) (hF : F.Pure) (hR : R σ τ) (o : Ref) (key : Utf16) : textAt τ (F.addr o) key = textAt σ o key := by
  unfold textAt
  rw [dataProperty_eq h hF hR]
  cases dataProperty σ (M.strLit key) 1000 o with
  | none => rfl
  | some v => cases v <;> first | rfl | (rw [Option.map_some, hF.sym])

theorem className_eq (h : Fills M F R) (hF : F.Pure) (hR : R σ τ) (o : Ref) : className τ (F.addr o) = className σ o := by
  unfold className
  rw [dataProperty_eq h hF hR]
  cases dataProperty σ (M.strLit u%"constructor") 1000 o with
  | none => rfl
  | some v => cases v <;> first
    | rfl
    | (rw [Option.map_some, hF.sym])
    | exact textAt_eq h hF hR _ _

theorem describe_eq (h : Fills M F R) (hF : F.Pure) (hR : R σ τ) (v : Value M) : describe τ (F.val v) = describe σ v := by
  cases v with
  | obj o => simp only [Filling.val, describe_obj, className_eq h hF hR, textAt_eq h hF hR]
  | sym r => rw [hF.sym]; rfl
  | bool b => cases b <;> rfl
  | _ => rfl

/-! ## The operations -/

/-- The operations of the host with a proof. The others are refused. -/
def allowed (a : AlgId) (args : List (Value M)) : Bool :=
  match args with
  | [] => Nat.beq a n%"Click.AwaitClick" || Nat.beq a n%"HostHasJob" || Nat.beq a n%"HostAwaitsTask"
  | [.str _] => Nat.beq a n%"HostPrint" || Nat.beq a n%"HostReportError"
  | [_] => Nat.beq a n%"HostReportError"
  | _ => false

theorem op_await (k : Nat) (σ : M.Store) (s : State M) :
    (hostOps M).op n%"Click.AwaitClick" [] k σ s = .choose (Host.choose isClick fun _ => (.enum n%"unused", σ, s)) := rfl
theorem op_hasJob (k : Nat) (σ : M.Store) (s : State M) : (hostOps M).op n%"HostHasJob" [] k σ s = .value (.bool !s.jobs.isEmpty) σ s := rfl
theorem op_awaitsTask (k : Nat) (σ : M.Store) (s : State M) : (hostOps M).op n%"HostAwaitsTask" [] k σ s =
    .value (.bool (s.tasks.any (fun t => Nat.beq t.1 s.running) || (firstDue s.running s.timers).isSome || awaitsNotification σ s)) σ s := rfl
theorem op_print (t : M.Str) (k : Nat) (σ : M.Store) (s : State M) : (hostOps M).op n%"HostPrint" [.str t] k σ s =
    .value Host.unused σ { s with ledger := s.ledger.log k (.write .stdout (textOf t ++ "\n").toUTF8) } := rfl
theorem op_report (v : Value M) (k : Nat) (σ : M.Store) (s : State M) : (hostOps M).op n%"HostReportError" [v] k σ s =
    .value Host.unused σ { s with ledger := s.ledger.report k .exception (describe σ v).1 (describe σ v).2 } := rfl

theorem HostUnder.log {es : List Entry} {k k' : Nat} {s t : State M} (h : HostUnder es k k' s t) (e : Host.Effect) :
    HostUnder es (k + 1) (k' + 1) { s with ledger := s.ledger.log (k + 1) e } { t with ledger := t.ledger.log (k' + 1) e } where
  logged := by
    obtain ⟨ms, h₁, h₂⟩ := h.logged
    refine ⟨ms ++ [.effect e s.ledger.current], h₁.log e, ?_⟩
    rw [← List.append_assoc, ← h.current]
    exact h₂.log e
  causes := h.causes
  current := h.current
  one := ⟨h.one.jobs, h.one.tasks, h.one.timers, h.one.lists⟩
  two := ⟨h.two.jobs, h.two.tasks, h.two.timers, h.two.lists⟩

theorem HostUnder.report {es : List Entry} {k k' : Nat} {s t : State M} (h : HostUnder es k k' s t) (kind : Host.ErrorKind) (name message : String) :
    HostUnder es (k + 1) (k' + 1) { s with ledger := s.ledger.report (k + 1) kind name message } { t with ledger := t.ledger.report (k' + 1) kind name message } where
  logged := by
    obtain ⟨ms, h₁, h₂⟩ := h.logged
    refine ⟨ms ++ [.error kind name message s.ledger.current], h₁.report kind name message, ?_⟩
    rw [← List.append_assoc, ← h.current]
    exact h₂.report kind name message
  causes := h.causes
  current := h.current
  one := ⟨h.one.jobs, h.one.tasks, h.one.timers, h.one.lists⟩
  two := ⟨h.two.jobs, h.two.tasks, h.two.timers, h.two.lists⟩

theorem awaits_nothing (σ : M.Store) {s : State M} (h : Quiet s) :
    (s.tasks.any (fun t => Nat.beq t.1 s.running) || (firstDue s.running s.timers).isSome || awaitsNotification σ s) = false := by
  unfold awaitsNotification
  rw [h.tasks, h.timers, h.lists]; rfl

/-- The operations of the host do the same under other addresses, whatever was logged before. -/
theorem host_goes (hs : Fills M F R) (hF : F.Pure) (es : List Entry) : HostGoes (hostOps M) F R (HostUnder es) allowed := by
  intro a args σ τ s t k k' ha hR hh
  rcases args with _ | ⟨v, _ | ⟨w, ws⟩⟩
  · simp only [allowed, Bool.or_eq_true, Nat.beq_eq] at ha
    rcases ha with (rfl | rfl) | rfl
    · rw [List.map_nil, op_await, op_await]
      refine .choose fun ch => ?_
      cases hc : isClick ch with
      | true =>
        exact .inr ⟨.enum n%"unused", σ, τ, s, t, Host.choose_valid.2 ⟨hc, rfl⟩, Host.choose_valid.2 ⟨hc, rfl⟩, hR, HostUnder.lasts es hh⟩
      | false => exact .inl ⟨Host.choose_invalid.2 hc, Host.choose_invalid.2 hc⟩
    · rw [List.map_nil, op_hasJob, op_hasJob, hh.one.jobs, hh.two.jobs]
      exact .value (v := .bool _) hR (HostUnder.lasts es hh)
    · rw [List.map_nil, op_awaitsTask, op_awaitsTask, awaits_nothing σ hh.one, awaits_nothing τ hh.two]
      exact .value (v := .bool _) hR (HostUnder.lasts es hh)
  · have report : AnswersAlike F R (HostUnder es (k + 1) (k' + 1)) ((hostOps M).op n%"HostReportError" [v] (k + 1) σ s)
        ((hostOps M).op n%"HostReportError" [F.val v] (k' + 1) τ t) := by
      rw [op_report, op_report, describe_eq hs hF hR]
      exact .value (v := .enum _) hR (hh.report ..)
    cases v with
    | str x =>
      simp only [allowed, Bool.or_eq_true, Nat.beq_eq] at ha
      rcases ha with rfl | rfl
      · show AnswersAlike F R _ ((hostOps M).op n%"HostPrint" [.str x] (k + 1) σ s) ((hostOps M).op n%"HostPrint" [.str x] (k' + 1) τ t)
        rw [op_print, op_print]
        exact .value (v := .enum _) hR (hh.log _)
      · exact report
    | _ =>
      obtain rfl := Nat.beq_eq.mp ha
      exact report
  · cases v <;> cases ha

/-- The only choice there is. -/
def click : Host.Choice := .userEvent (.click "button")

theorem isClick_iff (ch : Host.Choice) : isClick ch = true ↔ ch = click := by
  constructor
  · intro h
    unfold isClick at h
    split at h
    · rfl
    · cases h
  · rintro rfl; rfl

theorem asks_for : AsksFor (hostOps M) allowed [click] := by
  intro a args k σ s g ch x ha ho hx
  rcases args with _ | ⟨v, _ | ⟨w, ws⟩⟩
  · simp only [allowed, Bool.or_eq_true, Nat.beq_eq] at ha
    rcases ha with (rfl | rfl) | rfl
    · rw [op_await] at ho
      cases ho
      exact List.mem_singleton.2 ((isClick_iff ch).1 (Host.choose_valid.1 hx).1)
    · rw [op_hasJob] at ho; cases ho
    · rw [op_awaitsTask] at ho; cases ho
  · have report (h : (hostOps M).op n%"HostReportError" [v] k σ s = .choose g) : False := by rw [op_report] at h; cases h
    cases v with
    | str y =>
      simp only [allowed, Bool.or_eq_true, Nat.beq_eq] at ha
      rcases ha with rfl | rfl
      · rw [op_print] at ho; cases ho
      · exact (report ho).elim
    | _ => obtain rfl := Nat.beq_eq.mp ha; exact (report ho).elim
  · cases v <;> cases ha

end Minify.Click
