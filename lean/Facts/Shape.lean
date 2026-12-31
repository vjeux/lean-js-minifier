import Facts.Filling

/-!
# What is known of an unknown

An unknown can be known to be a Number, or a String that is not longer than so many code units. That answers most of what the steps of the standard ask of it: whether
it is an object, a Reference Record, a String. `Shape.isA` gives the answer when it is the same for every value of the shape, and `none` when it depends on which
one it is. A new shape needs a case in `Has`, in the questions here, and in their proofs (spec 025 FR3).
-/

namespace Facts

open Ecma Ecma.Machine Ecma.Notation

/-- What a value is known to be. -/
inductive Shape where
  | number
  | string (most : Nat)
deriving DecidableEq, Repr

/-- A value has a shape. -/
inductive Shape.Has {M : Model} : Shape → Value M → Prop where
  | number (x : M.Number) : Shape.Has .number (.num x)
  | string {most : Nat} (s : M.Str) (h : M.strLength s ≤ most) : Shape.Has (.string most) (.str s)

/-- Whether each value of a shape is of a kind. -/
def Shape.isKind : Shape → Kind → Option Bool
  | _, .languageValue => some true
  | .number, .integralNumber | .number, .nonNegativeIntegralNumber | .number, .nonNegativeFiniteNumber => none
  | .string _, .propertyKey => some true
  | .string _, .arrayIndex => none
  | _, _ => some false

mutual
/-- Whether each value of a shape is of a type. -/
def Shape.isA (s : Shape) : Ty → Option Bool
  | .any => some true
  | .number => some (match s with | .number => true | _ => false)
  | .string => some (match s with | .string _ => true | _ => false)
  | .undefined | .null | .boolean | .symbol | .bigint | .object => some false
  | .kind k => s.isKind k
  | .lit _ | .interval _ _ _ => none
  | .record _ | .recordWith _ _ | .listOf _ | .nonEmptyListOf _ | .completion _ _ | .node _ | .errorObject _ | .withSlot _ => some false
  | .either ts => s.isAnyOf ts
  | .butNot t u => match s.isA t, s.isA u with
    | some a, some b => some (a && !b)
    | _, _ => none
/-- The same for one of some types. -/
def Shape.isAnyOf (s : Shape) : List Ty → Option Bool
  | [] => some false
  | t :: ts => match s.isA t, s.isAnyOf ts with
    | some a, some b => some (a || b)
    | _, _ => none
end

/-- Whether a value that is known is another one than each value of the shape. -/
def Shape.differs {S : Sorts} : Shape → Val S → Bool
  | .number, .num _ | .string _, .str _ => false
  | _, _ => true

variable {M : Model} {s : Shape} {v : Value M}

theorem Shape.differs_sound (hv : s.Has v) {w : Value M} (h : s.differs w = true) : isSame v w = false ∧ isSame w v = false := by
  cases hv <;> cases w <;> first
    | (cases h; done)
    | exact ⟨rfl, rfl⟩
    | (rename_i k; cases k <;> exact ⟨rfl, rfl⟩)

theorem Shape.isKind_sound (hv : s.Has v) (E : Env M) (σ : M.Store) {k : Kind} {b : Bool} (h : s.isKind k = some b) : Machine.isKind E σ v k = b := by
  cases hv <;> cases k <;> first
    | (cases h; done)
    | (cases h; rfl)

mutual
/-- spec 025 FR3: what a shape answers is so for each value that has it, in every store. -/
theorem Shape.isA_sound (hv : s.Has v) (E : Env M) (σ : M.Store) : ∀ {t : Ty} {b : Bool}, s.isA t = some b → isAIn false E σ t v = b
  | .any, _, h => by cases h; rfl
  | .number, _, h | .string, _, h | .undefined, _, h | .null, _, h | .boolean, _, h | .symbol, _, h | .bigint, _, h | .object, _, h => by
    cases hv <;> cases h <;> rfl
  | .kind k, _, h => by simp only [isAIn, Bool.false_and]; exact s.isKind_sound hv E σ h
  | .lit _, _, h | .interval _ _ _, _, h => by cases h
  | .record _, _, h | .recordWith _ _, _, h | .listOf _, _, h | .nonEmptyListOf _, _, h | .completion _ _, _, h | .node _, _, h | .errorObject _, _, h
  | .withSlot _, _, h => by cases hv <;> cases h <;> rfl
  | .either ts, _, h => by simp only [isAIn]; exact Shape.isAnyOf_sound hv E σ h
  | .butNot t u, b, h => by
    simp only [Shape.isA] at h
    split at h
    · next a c ha hc => cases h; simp only [isAIn, Shape.isA_sound hv E σ ha, Shape.isA_sound hv E σ hc]
    · cases h
theorem Shape.isAnyOf_sound (hv : s.Has v) (E : Env M) (σ : M.Store) : ∀ {ts : List Ty} {b : Bool}, s.isAnyOf ts = some b → isAnyOfIn false E σ ts v = b
  | [], _, h => by cases h; rfl
  | t :: ts, b, h => by
    simp only [Shape.isAnyOf] at h
    split at h
    · next a c ha hc =>
      cases h
      simp only [isAnyOfIn, Shape.isA_sound hv E σ ha, Shape.isAnyOf_sound hv E σ hc]
      cases a <;> rfl
    · cases h
end

end Facts
