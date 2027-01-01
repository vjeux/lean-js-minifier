import Minify.Run.Click
import Minify.Run.Logged
import Facts.Follow

/-!
# The host of the page with a button, with unknowns

What a page shows can be unknown, too: the text of a count that is some number. So a run with unknowns has a host of its own, which keeps what was printed as a value that
may be an unknown. `host_goes` says that the real host does the same, with the values in their place, whatever it had logged before (lean-web-facts spec 025 FR2).
-/

namespace Minify.Click

open Ecma Ecma.Machine Host.Test Facts

/-- Nothing is left to do but to wait for the visitor. -/
structure Quiet {M : Model} (s : State M) : Prop where
  jobs : s.jobs = []
  tasks : s.tasks = []
  timers : s.timers = []
  lists : s.waiting.lists = []

/-! ## What is logged -/

/-- An entry of the log, whose text may be an unknown. -/
inductive Said (S : Sorts) where
  | printed (text : Val S) (cause : Host.CauseId)
  | error (kind : Host.ErrorKind) (name message : String) (cause : Host.CauseId)

instance {S : Sorts} [DecidableEq (Val S)] : DecidableEq (Said S)
  | .printed t c, .printed t' c' => decidable_of_iff (t = t' ∧ c = c') (by simp)
  | .error k n m c, .error k' n' m' c' => decidable_of_iff (k = k' ∧ n = n' ∧ m = m' ∧ c = c') (by simp)
  | .printed .., .error .. => isFalse (by simp)
  | .error .., .printed .. => isFalse (by simp)

/-- What the host keeps: the log, the causes, and the cause of what runs now. -/
structure Kept (S : Sorts) where
  log : List (Said S) := []
  causes : Host.Causes
  current : Host.CauseId

section
variable {M : Model}

/-- The String that a value is, when the unknowns are these. -/
def textUnder (u : Ref → Option (LanguageValue M.toSorts)) : Value M → M.Str
  | .str s => s
  | .sym r => match u r with
    | some ⟨.str s, _⟩ => s
    | _ => M.strLit u%""
  | _ => M.strLit u%""

theorem textUnder_val {F : Filling M.toSorts} {v : Value M} {s : M.Str} (h : F.val v = .str s) : textUnder F.unknown v = s := by
  cases v <;> first
    | (cases h; done)
    | (cases h; rfl)
    | (rename_i r
       cases hr : F.unknown r with
       | none => rw [F.val_sym hr] at h; cases h
       | some w =>
         rw [F.val_sym_unknown hr] at h
         obtain ⟨w, hw⟩ := w
         cases h
         simp only [textUnder, hr])

def line (s : M.Str) : Host.Effect := .write .stdout (textOf s ++ "\n").toUTF8

/-- What an entry is, when the unknowns are these. -/
def Said.entry (u : Ref → Option (LanguageValue M.toSorts)) : Said M.toSorts → Entry
  | .printed v c => .effect (line (textUnder u v)) c
  | .error k n m c => .error k n m c

/-! ## What an error says -/

/-- A property that is a String, as text, when that is known. -/
def _root_.Facts.Knowledge.textAt (K : Knowledge M.toSorts) (σ : M.Store) (o : Ref) (key : Utf16) : Option String :=
  match dataProperty σ (M.strLit key) 1000 o with
  | some v => match K.of v with
    | none => some (match v with | .str s => textOf s | _ => "")
    | some _ => none
  | none => some ""

/-- What an error says: the name of its constructor, and its message. -/
def _root_.Facts.Knowledge.describe (K : Knowledge M.toSorts) (σ : M.Store) (v : Value M) : Option (String × String) :=
  match v with
  | .obj o => match K.textAt σ o u%"message", dataProperty σ (M.strLit u%"constructor") 1000 o with
    | some m, some (.obj c) => (K.textAt σ c u%"name").map (·, m)
    | some m, _ => some ("", m)
    | none, _ => none
  | v => match K.of v with
    | none => some (Host.Test.describe σ v)
    | some _ => none

/-! ## The host -/

variable (M) in
/-- The host of a run with unknowns. It is asked for a click, for what is left to do, which is nothing, and to print. Everything else it refuses. -/
@[reducible] def unknownHost (K : Knowledge M.toSorts) : HostOps M where
  State := Kept M.toSorts
  Choice := Bool
  op a args _ σ s := match args with
    | [] => match Nat.beq a n%"Click.AwaitClick", Nat.beq a n%"HostHasJob" || Nat.beq a n%"HostAwaitsTask" with
      | true, _ => .choose fun b => match b with
        | true => some (.enum n%"unused", σ, s)
        | false => none
      | false, true => .value (.bool false) σ s
      | false, false => .stop (.unsupported a)
    | [v] => match Nat.beq a n%"HostPrint", Nat.beq a n%"HostReportError" with
      | true, _ => match K.shapeOf v with
        | some (.string _) => .value Host.unused σ { s with log := s.log ++ [.printed v s.current] }
        | _ => .stop (.unsupported a)
      | false, true => match K.describe σ v with
        | some (n, m) => .value Host.unused σ { s with log := s.log ++ [.error .exception n m s.current] }
        | none => .stop (.unsupported a)
      | false, false => .stop (.unsupported a)
    | _ => .stop (.unsupported a)

/-- The real host has logged `es`, and then what the other one has, with these values for the unknowns. Nothing waits in it. -/
structure HostUnder (es : List Entry) (u : Ref → Option (LanguageValue M.toSorts)) (k k' : Nat) (s : Kept M.toSorts) (t : State M) : Prop where
  logged : Logged t.ledger k' (es ++ s.log.map (Said.entry u))
  causes : t.ledger.causes = s.causes
  current : t.ledger.current = s.current
  quiet : Quiet t

theorem HostUnder.lasts (es : List Entry) (u : Ref → Option (LanguageValue M.toSorts)) : Lasts (HostUnder es u) :=
  fun j h => { h with logged := h.logged.later (by omega) }

variable {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store}

theorem dataProperty_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (key : M.Str) : ∀ (fuel : Nat) (o : Ref),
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
      | sym r => rcases hF.cases r with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> rfl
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

theorem describe_obj (σ : M.Store) (o : Ref) : Host.Test.describe σ (.obj o) = (className σ o, textAt σ o u%"message") := rfl

theorem textAt_sound (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {o : Ref} {key : Utf16} {t : String} (ht : K.textAt σ o key = some t) :
    textAt τ (F.addr o) key = t := by
  unfold Knowledge.textAt at ht
  unfold textAt
  rw [dataProperty_eq h hF hR]
  split at ht
  · next v hv =>
    rw [hv]
    split at ht
    · next hn =>
      cases ht
      cases v <;> first
        | rfl
        | (rw [Option.map_some, hF.sym hn]; rfl)
    · cases ht
  · next hv => rw [hv]; cases ht; rfl

theorem className_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (o : Ref) : className τ (F.addr o) =
    match dataProperty σ (M.strLit u%"constructor") 1000 o with
    | some (.obj c) => textAt τ (F.addr c) u%"name"
    | _ => "" := by
  unfold className
  rw [dataProperty_eq h hF hR]
  cases dataProperty σ (M.strLit u%"constructor") 1000 o with
  | none => rfl
  | some v => cases v <;> first
    | rfl
    | (rcases hF.cases _ with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [Option.map_some, e])

theorem describe_sound (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) {v : Value M} {d : String × String} (hd : K.describe σ v = some d) :
    Host.Test.describe τ (F.val v) = d := by
  have other (hv : ∀ o, v ≠ .obj o) (hd : (match K.of v with | none => some (Host.Test.describe σ v) | some _ => none) = some d) : Host.Test.describe τ (F.val v) = d := by
    split at hd
    · next hn =>
      cases hd
      cases v <;> first
        | exact absurd rfl (hv _)
        | rfl
        | (rw [hF.sym hn]; rfl)
        | (rename_i b; cases b <;> rfl)
    · cases hd
  cases v with
  | obj o =>
    simp only [Filling.val, describe_obj, className_eq h hF hR]
    unfold Knowledge.describe at hd
    cases hm : K.textAt σ o u%"message" with
    | none => simp only [hm] at hd; cases hd
    | some m =>
      rw [textAt_sound h hF hR hm]
      cases hc : dataProperty σ (M.strLit u%"constructor") 1000 o with
      | none => simp only [hm, hc] at hd; cases hd; rfl
      | some w => cases w with
        | obj c =>
          simp only [hm, hc] at hd
          obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 hd
          exact congrArg (·, m) (textAt_sound h hF hR hn)
        | _ => simp only [hm, hc] at hd; cases hd; rfl
  | _ => exact other (fun _ e => by cases e) hd

/-! ## The real host does the same -/

theorem op_await (k : Nat) (σ : M.Store) (s : State M) :
    (hostOps M).op n%"Click.AwaitClick" [] k σ s = .choose (Host.choose isClick fun _ => (.enum n%"unused", σ, s)) := rfl
theorem op_hasJob (k : Nat) (σ : M.Store) (s : State M) : (hostOps M).op n%"HostHasJob" [] k σ s = .value (.bool !s.jobs.isEmpty) σ s := rfl
theorem op_awaitsTask (k : Nat) (σ : M.Store) (s : State M) : (hostOps M).op n%"HostAwaitsTask" [] k σ s =
    .value (.bool (s.tasks.any (fun t => Nat.beq t.1 s.running) || (firstDue s.running s.timers).isSome || awaitsNotification σ s)) σ s := rfl
theorem op_print (t : M.Str) (k : Nat) (σ : M.Store) (s : State M) : (hostOps M).op n%"HostPrint" [.str t] k σ s =
    .value Host.unused σ { s with ledger := s.ledger.log k (line t) } := rfl
theorem op_report (v : Value M) (k : Nat) (σ : M.Store) (s : State M) : (hostOps M).op n%"HostReportError" [v] k σ s =
    .value Host.unused σ { s with ledger := s.ledger.report k .exception (Host.Test.describe σ v).1 (Host.Test.describe σ v).2 } := rfl

theorem awaits_nothing (σ : M.Store) {s : State M} (h : Quiet s) :
    (s.tasks.any (fun t => Nat.beq t.1 s.running) || (firstDue s.running s.timers).isSome || awaitsNotification σ s) = false := by
  unfold awaitsNotification
  rw [h.tasks, h.timers, h.lists]; rfl

theorem HostUnder.log {es : List Entry} {u : Ref → Option (LanguageValue M.toSorts)} {k k' : Nat} {s : Kept M.toSorts} {t : State M} (h : HostUnder es u k k' s t)
    (v : Value M) : HostUnder es u (k + 1) (k' + 1) { s with log := s.log ++ [.printed v s.current] }
      { t with ledger := t.ledger.log (k' + 1) (line (textUnder u v)) } where
  logged := by
    rw [List.map_append, ← List.append_assoc, ← h.current]
    exact h.logged.log _
  causes := h.causes
  current := h.current
  quiet := ⟨h.quiet.jobs, h.quiet.tasks, h.quiet.timers, h.quiet.lists⟩

theorem HostUnder.report {es : List Entry} {u : Ref → Option (LanguageValue M.toSorts)} {k k' : Nat} {s : Kept M.toSorts} {t : State M} (h : HostUnder es u k k' s t)
    (kind : Host.ErrorKind) (name message : String) : HostUnder es u (k + 1) (k' + 1) { s with log := s.log ++ [.error kind name message s.current] }
      { t with ledger := t.ledger.report (k' + 1) kind name message } where
  logged := by
    rw [List.map_append, ← List.append_assoc, ← h.current]
    exact h.logged.report _ _ _
  causes := h.causes
  current := h.current
  quiet := ⟨h.quiet.jobs, h.quiet.tasks, h.quiet.timers, h.quiet.lists⟩

/-- The one choice of the host with unknowns that stands for a choice of the page: whether it is a click. -/
def standsFor (ch : Host.Choice) (x : Bool) : Prop := x = isClick ch

/-- lean-web-facts spec 025 FR2: the real host does what the other one does, with values in the place of the unknowns, whatever it had logged before. -/
theorem host_goes (hs : Fills M F R) (hF : F.Knows K) (es : List Entry) :
    HostGoes (unknownHost M K) (hostOps M) (fun _ _ => standsFor) F R (HostUnder es F.unknown) := by
  intro a args σ τ s t k k' hR hh
  rcases args with _ | ⟨v, _ | ⟨w, ws⟩⟩
  · simp only [unknownHost]
    split
    · next ha =>
      obtain rfl := Nat.beq_eq.mp ha
      show AnswersAlike _ _ _ _ _ ((hostOps M).op n%"Click.AwaitClick" [] (k' + 1) τ t)
      rw [op_await]
      refine .choose fun ch x hx => ?_
      cases hx
      cases hc : isClick ch with
      | true => exact .inr ⟨.enum n%"unused", σ, τ, s, t, rfl, Host.choose_valid.2 ⟨hc, rfl⟩, hR, HostUnder.lasts es _ 0 hh⟩
      | false => exact .inl ⟨rfl, Host.choose_invalid.2 hc⟩
    · next _ ha =>
      rw [Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq] at ha
      rcases ha with rfl | rfl
      · show AnswersAlike _ _ _ _ _ ((hostOps M).op n%"HostHasJob" [] (k' + 1) τ t)
        rw [op_hasJob, hh.quiet.jobs]
        exact .value (v := .bool _) hR (HostUnder.lasts es _ 0 hh)
      · show AnswersAlike _ _ _ _ _ ((hostOps M).op n%"HostAwaitsTask" [] (k' + 1) τ t)
        rw [op_awaitsTask, awaits_nothing τ hh.quiet]
        exact .value (v := .bool _) hR (HostUnder.lasts es _ 0 hh)
    · exact .stop
  · simp only [unknownHost]
    split
    · next ha =>
      obtain rfl := Nat.beq_eq.mp ha
      split
      · next most hv =>
        have hx := shapeOf_has hF hv
        have ht : ∃ x, F.val v = .str x := by revert hx; generalize F.val v = w; intro hx; cases hx; exact ⟨_, rfl⟩
        obtain ⟨x, hx⟩ := ht
        show AnswersAlike _ _ _ _ _ ((hostOps M).op n%"HostPrint" [F.val v] (k' + 1) τ t)
        rw [hx, op_print, ← textUnder_val hx]
        exact .value (v := .enum _) hR (hh.log v)
      · exact .stop
    · next _ ha =>
      obtain rfl := Nat.beq_eq.mp ha
      split
      · next n m hd =>
        show AnswersAlike _ _ _ _ _ ((hostOps M).op n%"HostReportError" [F.val v] (k' + 1) τ t)
        rw [op_report, describe_sound hs hF hR hd]
        exact .value (v := .enum _) hR (hh.report ..)
      · exact .stop
    · exact .stop
  · exact .stop

end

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

end Minify.Click
