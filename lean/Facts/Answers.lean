import Facts.Values

/-!
# What an implementation answers

ECMA-262 leaves some operations to an implementation (`Ops.implementation`), and lean-web's exact model answers those about calendars itself. It reads numbers, and makes new
Records, so what it answers doesn't depend on where the cells are (spec 020 FR8). `Facts.Zones` has what the profiles of engines answer about time zones.
-/

namespace Facts.Exact

open Ecma EcmaEngine

variable {F : Filling sorts} {σ τ : Store}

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

/-- spec 020 FR8: what lean-web answers about calendars goes along with every filling. -/
theorem calendars_filled : AnswersFilled Calendars.answer where
  filled {F σ τ} what args h hk := by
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

/-! ## The model with an implementation -/

/-- What the exact model answers with an implementation: what that answers, and otherwise what the model knows itself. -/
theorem withAnswers_filled (p : Profile) (answers : Answers) [ha : AnswersFilled answers] : AnswersFilled (withAnswers p answers).implementation where
  filled {F σ τ} what args h hk := by
    have hx := ha.filled what args h hk
    show AnswerFilled F (Filled F) (match answers what args σ with | some answer => some answer | none => Calendars.answer what args σ)
      (match answers what (args.map F.val) τ with | some answer => some answer | none => Calendars.answer what (args.map F.val) τ)
    revert hx
    generalize answers what args σ = x, answers what (args.map F.val) τ = y
    intro hx
    cases hx with
    | none => exact calendars_filled.filled what args h hk
    | ok h => exact .ok h
    | error => exact .error

/-- spec 020 FR8: every operation of the exact store, and its implementation, does with unknowns what it does with the values in their place. -/
theorem fills (p : Profile) (answers : Answers) [AnswersFilled answers] (F : Filling sorts) : Fills (withAnswers p answers) F (Filled F) :=
  fills_of p answers F (withAnswers_filled p answers)

/-- An implementation that answers nothing. -/
instance : AnswersFilled fun _ _ _ => none := ⟨fun _ _ _ _ => .none⟩

end Facts.Exact
