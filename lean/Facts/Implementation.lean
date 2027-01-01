import Facts.Values
import Intl.Zones.Profiles

/-!
# What lean-web's implementations answer

ECMA-262 leaves some operations to an implementation, and lean-web's profiles answer those about calendars and time zones. They read numbers and names, and make new Lists and
Records, so what they answer doesn't depend on where the cells are. `Exact.fills` holds for a page with them (spec 020 FR8).
-/

namespace Facts.Exact

open Ecma EcmaEngine

variable {F : Filling sorts} {σ τ : Store}

/-! ## Values -/

/-- The integer that a value is. -/
def int? : Val sorts → Option Int
  | .math (.int n) => some n
  | _ => none

theorem int?_eq (v : Val sorts) : int? (F.val v) = int? v := by
  cases v with
  | sym r => by_unknown
  | _ => rfl

/-- A new cell, when its fields go along. -/
theorem alloc_filled (h : Filled F σ τ) (k : Name) {fs gs : List (Name × Val sorts)} (hf : gs = F.fields fs) (to : Ref → Val sorts) (ht : ∀ r, F.val (to r) = to (F.addr r)) :
    AnswerFilled F (Filled F) (some (.ok (to (σ.alloc k fs).1, (σ.alloc k fs).2))) (some (.ok (to (τ.alloc k gs).1, (τ.alloc k gs).2))) := by
  rw [hf, h.alloc_ref, ← ht]
  exact .ok (h.alloc k fs)

/-! ## Calendars -/

theorem dateIn_eq (h : Filled F σ τ) (r : Ref) : Calendars.dateIn τ (F.addr r) = Calendars.dateIn σ r := by
  have is (ρ : Store) (r : Ref) : Calendars.dateIn ρ r = match int? (ρ.field r n%"Year"), int? (ρ.field r n%"Month"), int? (ρ.field r n%"Day") with
      | some y, some m, some d => some (y, m, d)
      | _, _, _ => none := by
    unfold Calendars.dateIn
    generalize ρ.field r n%"Year" = a, ρ.field r n%"Month" = b, ρ.field r n%"Day" = c
    cases a with
    | math a => cases a with
      | int y => cases b with
        | math b => cases b with
          | int m => cases c with
            | math c => cases c <;> rfl
            | _ => rfl
          | _ => rfl
        | _ => rfl
      | _ => rfl
    | _ => rfl
  rw [is, is, h.field, h.field, h.field, int?_eq, int?_eq, int?_eq]

theorem isoDate_filled (h : Filled F σ τ) (day : Int) : AnswerFilled F (Filled F) (some (.ok (Calendars.isoDate σ day))) (some (.ok (Calendars.isoDate τ day))) := by
  unfold Calendars.isoDate
  split
  · next y m d _ => exact alloc_filled h _ rfl .record fun _ => rfl

theorem calendarDate_filled (h : Filled F σ τ) (calendar : List Nat) (C : Calendars.Rule) (day : Int) :
    AnswerFilled F (Filled F) (some (.ok (Calendars.calendarDate calendar C day σ))) (some (.ok (Calendars.calendarDate calendar C day τ))) := by
  have hs := h.alloc n%"Year-Week Record" [(n%"Week", .undefined), (n%"Year", .undefined)]
  unfold Calendars.calendarDate
  refine alloc_filled hs _ ?_ .record fun _ => rfl
  rw [show τ.size = F.addr σ.size from (h.next 0).symm]
  cases Calendars.eraOf calendar day (C.partsOf day).year <;> rfl

theorem calendars_filled : AnswersFilled F Calendars.answer := by
  intro σ τ what args h hk
  replace hk : Known F args := hk
  rcases args with _ | ⟨v, rest⟩
  · exact .none
  · cases v with
    | str calendar =>
      replace hk := hk.tail
      simp only [List.map_cons, Filling.val, Calendars.answer]
      cases Calendars.ruleOf calendar.units with
      | none => exact .none
      | some C =>
        peel 12
        all_goals (try simp only [known_cons, Filling.isUnknown, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hk)
        all_goals first
          | exact .none
          | (simp only [List.map_cons, Filling.val, hk]; exact .none)
          | (simp only [List.map_cons, List.map_nil, Filling.val, dateIn_eq h]
             repeat' split
             all_goals first
               | exact .none
               | exact .ok h
               | exact isoDate_filled h _
               | exact calendarDate_filled h ..)
    | sym r => rw [List.map_cons, F.val_known hk.head]; exact .none
    | _ => exact .none

/-! ## Time zones -/

open Intl.Zones

theorem nameIn_eq {v : Val sorts} (hv : F.isUnknown v = false) : nameIn (F.val v) = nameIn v := by
  cases v with
  | sym r => rw [F.val_known hv]; rfl
  | _ => rfl

/-- A new List of values that have no address in them. -/
theorem listOf_filled (h : Filled F σ τ) {vs : List (Val sorts)} (hv : vs.map F.val = vs) :
    AnswerFilled F (Filled F) (some (.ok (listOf vs σ))) (some (.ok (listOf vs τ))) := by
  have hs := (h.alloc n%"List" []).setElems (σ.alloc n%"List" []).1 vs
  rw [hv, ← h.alloc_ref n%"List" []] at hs
  have hn := AnswerFilled.ok (F := F) (R := Filled F) (v := .list (σ.alloc n%"List" []).1) hs
  rw [show F.val (.list (σ.alloc n%"List" []).1) = .list (F.addr (σ.alloc n%"List" []).1) from rfl, ← h.alloc_ref n%"List" []] at hn
  exact hn

theorem integersOf_eq (h : Filled F σ τ) (r : Ref) (names : List Name) : integersOf τ (F.addr r) names = integersOf σ r names := by
  unfold integersOf
  refine congrArg (fun f => List.mapM f names) (funext fun f => ?_)
  rw [h.field]
  exact int?_eq _

theorem integers_eq : ∀ {vs : List (Val sorts)}, (vs.map F.val).mapM int? = vs.mapM int?
  | [] => rfl
  | v :: vs => by rw [List.map_cons, List.mapM_cons, List.mapM_cons, int?_eq, integers_eq]

theorem clockIn_eq (h : Filled F σ τ) {args : List (Val sorts)} (hk : Known F args) : clockIn τ (args.map F.val) = clockIn σ args := by
  have numbers (ρ : Store) (args : List (Val sorts)) (hn : ∀ r, args ≠ [.record r]) : clockIn ρ args = (args.mapM int?).bind clockOf := by
    unfold clockIn
    split
    · next r => exact absurd rfl (hn r)
    · show (List.mapM (m := Option) _ args).bind clockOf = _
      refine congrArg (fun f : Val sorts → Option Int => (args.mapM f).bind clockOf) (funext fun v => ?_)
      cases v <;> first
        | rfl
        | (rename_i a; cases a <;> rfl)
  by_cases hr : ∃ r, args = [.record r]
  · obtain ⟨r, rfl⟩ := hr
    simp only [List.map_cons, List.map_nil, Filling.val, clockIn, h.field]
    generalize σ.field r n%"ISODate" = a, σ.field r n%"Time" = b
    cases a with
    | record date => cases b with
      | record time => simp only [Filling.val, integersOf_eq h]
      | sym r => by_unknown
      | _ => rfl
    | sym r => by_unknown
    | _ => rfl
  · rw [numbers σ args fun r e => hr ⟨r, e⟩, numbers τ _ fun r e => ?_, integers_eq]
    rcases args with _ | ⟨v, _ | ⟨w, ws⟩⟩
    · cases e
    · have e := (List.cons.inj e).1
      cases v <;> first
        | (cases e; done)
        | exact hr ⟨_, rfl⟩
        | (rw [F.val_known hk.head] at e; cases e)
    · cases (List.cons.inj e).2

theorem bind_filled {α : Type} (o : Option α) {f g : α → Option (Except Name (Val sorts × Store))} (hf : ∀ a, AnswerFilled F (Filled F) (f a) (g a)) :
    AnswerFilled F (Filled F) (o.bind f) (o.bind g) := by
  cases o with
  | none => exact .none
  | some a => exact hf a

theorem ite_filled {c : Prop} [Decidable c] {x x' y y' : Option (Except Name (Val sorts × Store))} (hx : AnswerFilled F (Filled F) x x') (hy : AnswerFilled F (Filled F) y y') :
    AnswerFilled F (Filled F) (if c then x else y) (if c then x' else y') := by
  by_cases hc : c
  · rw [ite_eq_left hc, ite_eq_left hc]; exact hx
  · rw [ite_eq_right hc, ite_eq_right hc]; exact hy

/-- Goes through the arguments of an operation that has an answer to a name and a number alone, and leaves that case. -/
macro "by_two" args:ident hk:ident : tactic => `(tactic| (
  rcases $args:ident with _ | ⟨a, _ | ⟨b, bs⟩⟩ <;> try exact .none
  cases b <;> cases bs <;> first
    | exact .none
    | (rw [List.map_cons, List.map_cons, F.val_known (Known.head (Known.tail $hk))]; exact .none)
    | simp only [List.map_cons, List.map_nil, Filling.val, nameIn_eq (Known.head $hk)]))

theorem zoned_filled (Z : Zoned) : AnswersFilled F Z.answers := by
  intro σ τ what args h hk
  replace hk : Known F args := hk
  unfold Zoned.answers
  -- by the operations, in their order there
  refine ite_filled ?offset (ite_filled ?instants (ite_filled ?transition (ite_filled (.ok h) (ite_filled (listOf_filled h (by rw [List.map_map]; rfl))
    (ite_filled ?primary (ite_filled (.ok h) (ite_filled (ite_filled .none .error) (ite_filled ?before .none))))))))
  case offset =>
    by_two args hk
    exact bind_filled _ fun _ => .ok h
  case instants =>
    cases args with
    | nil => exact .none
    | cons a time =>
      simp only [List.map_cons, nameIn_eq hk.head, clockIn_eq h hk.tail]
      exact bind_filled _ fun _ => bind_filled _ fun _ => listOf_filled h (by rw [List.map_map]; rfl)
  case transition =>
    by_two args hk
    exact bind_filled _ fun T => by split <;> exact .ok h
  case primary =>
    rcases args with _ | ⟨a, _ | ⟨b, bs⟩⟩
    · exact .none
    · simp only [List.map_cons, List.map_nil, nameIn_eq hk.head]
      exact bind_filled _ fun _ => .ok h
    · exact .none
  case before =>
    by_two args hk
    refine bind_filled _ fun T => ?_
    split
    · exact bind_filled _ fun _ => listOf_filled h rfl
    · exact .none

/-- spec 020 FR8: what a profile answers about time zones goes along with every filling. -/
theorem zones_filled (p : Profile) : AnswersFilled F (Intl.Zones.answers p) := by
  intro σ τ what args h hk
  unfold Intl.Zones.answers
  cases ofProfile p with
  | none => exact .none
  | some zones =>
    refine ite_filled ?_ .none
    cases zones.get with
    | none => exact .error
    | some zones => exact zoned_filled _ what args h hk

/-- And so does all that a model answers that has such answers before its own. -/
theorem withAnswers_filled (p : Profile) {answers : Answers} (ha : AnswersFilled F answers) : AnswersFilled F (withAnswers p answers).implementation := by
  intro σ τ what args h hk
  have hx := ha what args h hk
  show AnswerFilled F (Filled F) (match answers what args σ with | some answer => some answer | none => Calendars.answer what args σ)
    (match answers what (args.map F.val) τ with | some answer => some answer | none => Calendars.answer what (args.map F.val) τ)
  revert hx
  generalize answers what args σ = x, answers what (args.map F.val) τ = y
  intro hx
  cases hx with
  | none => exact calendars_filled what args h hk
  | ok h => exact .ok h
  | error => exact .error

/-- spec 020 FR8: `fills`, for the model of a page with the time zones of its profile. -/
theorem fills_zones (p : Profile) (F : Filling sorts) : Fills (withAnswers p (Intl.Zones.answers p)) F (Filled F) := fills p _ F (withAnswers_filled p (zones_filled p))

end Facts.Exact
