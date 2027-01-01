import Facts.Shape
import Facts.Operation
import Facts.Alike

/-!
# What is known of the unknowns

`F.Knows S` says that the unknowns of `F` are the Symbols that `S` has a shape for, and that each of them has that shape. A value is `clear` when there
is no unknown in it, however deep. Where nothing is unknown, all values are clear, and `F` is a renaming of addresses (spec 025 FR3).
-/

namespace Facts

open Ecma Ecma.Machine

/-- What is known of the unknowns: the shape of each, and which of them is the value that an operation gives for some others. `pieces` says of one that is a concatenation what
it was put together from. That only helps to find it again, so nobody has to trust it (`Knowledge.partsOf`). -/
structure Knowledge (S : Sorts) where
  shape : Ref → Option Shape
  make : Op → List (Val S) → Option (Val S)
  pieces : Ref → Option (List (Val S))

/-- Nothing is unknown. -/
def Knowledge.nothing {S : Sorts} : Knowledge S := ⟨fun _ => none, fun _ _ => none, fun _ => none⟩

mutual
/-- Whether no unknown is in a value. -/
def Knowledge.clear {S : Sorts} (K : Knowledge S) : Val S → Bool
  | .sym r => (K.shape r).isNone
  | .completion _ v w => K.clear v && K.clear w
  | .closure _ vs | .rest vs => K.clears vs
  | .prop _ k => K.clear k
  | _ => true
def Knowledge.clears {S : Sorts} (K : Knowledge S) : List (Val S) → Bool
  | [] => true
  | v :: vs => K.clear v && K.clears vs
end

/-- What is known of a value, if it is an unknown. -/
def Knowledge.of {S : Sorts} (K : Knowledge S) : Val S → Option Shape
  | .sym r => K.shape r
  | _ => .none

/-- What comes of what is known: a result, or what would have to be known to have one, which is the value of an operation for some arguments, and `none` where no such value would help.
Only whoever looks for the terms and questions that are missing reads that, so nothing is proved of it. -/
abbrev Told (S : Sorts) (α : Type) := Except (Option (Op × List (Val S))) α

/-- The value of an operation, when it is known. -/
def Knowledge.valueOf {S : Sorts} (K : Knowledge S) (op : Op) (vs : List (Val S)) : Told S (Val S) :=
  match K.make op vs with
  | some v => .ok v
  | none => .error (some (op, vs))

/-- The answer to a question, when it is known. -/
def Knowledge.answer {S : Sorts} (K : Knowledge S) (op : Op) (vs : List (Val S)) : Told S Bool :=
  match K.make op vs with
  | some (.bool b) => .ok b
  | _ => .error (some (op, vs))

theorem toOption_ok {ε α : Type} {x : Except ε α} {a : α} (h : x.toOption = some a) : x = .ok a := by
  cases x with
  | error => cases h
  | ok b => cases h; rfl

variable {M : Model}

structure Filling.Knows (F : Filling M.toSorts) (K : Knowledge M.toSorts) : Prop where
  known : ∀ r, K.shape r = none → F.unknown r = none
  has : ∀ r s, K.shape r = some s → ∃ w, F.unknown r = some w ∧ s.Has (M := M) w.val
  made : ∀ op vs v w, K.make op vs = some v → op.value (vs.map F.val) = some w → F.val v = w

variable {F : Filling M.toSorts} {K : Knowledge M.toSorts}

theorem Filling.Pure.knows (hF : F.Pure) : F.Knows Knowledge.nothing := ⟨fun r _ => hF r, fun _ _ h => (by cases h), fun _ _ _ _ h => by cases h⟩

namespace Filling.Knows

theorem sym (hF : F.Knows K) {r : Ref} (h : K.shape r = none) : F.val (.sym r) = .sym (F.addr r) := F.val_sym (hF.known r h)

theorem val_has (hF : F.Knows K) {v : Value M} {s : Shape} (h : K.of v = some s) : s.Has (F.val v) := by
  cases v <;> first
    | (cases h; done)
    | (obtain ⟨w, hw, hs⟩ := hF.has _ _ h; rw [F.val_sym_unknown hw]; exact hs)

/-- A Symbol stays one, or was an unknown Number or an unknown String. -/
theorem cases (hF : F.Knows K) (r : Ref) :
    F.val (.sym r) = .sym (F.addr r) ∨ (∃ x, F.val (.sym r) = (.num x : Value M)) ∨ ∃ s, F.val (.sym r) = (.str s : Value M) := by
  cases h : K.shape r with
  | none => exact .inl (hF.sym h)
  | some s =>
    have := hF.val_has (v := .sym r) h
    revert this; generalize F.val (.sym r) = v; intro hv
    cases hv with
    | number x => exact .inr (.inl ⟨x, rfl⟩)
    | string s _ => exact .inr (.inr ⟨s, rfl⟩)

theorem valueOf (hF : F.Knows K) {op : Op} {vs : List (Value M)} {v w : Value M} (h : K.valueOf op vs = .ok v) (hv : op.value (vs.map F.val) = some w) : F.val v = w := by
  unfold Knowledge.valueOf at h
  split at h
  · next hm => cases h; exact hF.made _ _ _ _ hm hv
  · cases h

theorem answer (hF : F.Knows K) {op : Op} {vs : List (Value M)} {b c : Bool} (h : K.answer op vs = .ok b) (hv : op.value (vs.map F.val) = some (.bool c)) : c = b := by
  unfold Knowledge.answer at h
  split at h
  · next hm => cases h; cases (hF.made _ _ _ _ hm hv).symm; rfl
  · cases h

theorem isUnknown (hF : F.Knows K) {v : Value M} (h : K.clear v = true) : F.isUnknown v = false := by
  cases v <;> first
    | rfl
    | exact F.isUnknown_sym.2 (hF.known _ (Option.isNone_iff_eq_none.1 h))

theorem clear_sym (_ : F.Knows K) {r : Ref} (h : K.clear (.sym r : Value M) = true) : K.shape r = none := Option.isNone_iff_eq_none.1 h

/-- Arguments without unknowns are known. -/
theorem of_clears (hF : F.Knows K) : ∀ {vs : List (Value M)}, K.clears vs = true → Known F vs
  | [], _ => fun _ h => by cases h
  | v :: vs, h => by
    simp only [Knowledge.clears, Bool.and_eq_true] at h
    exact known_cons.2 ⟨hF.isUnknown h.1, hF.of_clears h.2⟩

end Filling.Knows

mutual
theorem clear_none {S : Sorts} : ∀ v : Val S, (Knowledge.nothing : Knowledge S).clear v = true
  | .completion _ v w => by simp only [Knowledge.clear, clear_none v, clear_none w, Bool.and_self]
  | .closure _ vs | .rest vs => by simp only [Knowledge.clear, clears_none vs]
  | .prop _ k => by simp only [Knowledge.clear, clear_none k]
  | .sym _ | .undefined | .null | .bool _ | .str _ | .num _ | .big _ | .obj _ | .math _ | .enum _ | .list _ | .record _ | .alg _ | .node _ _ | .text _
  | .real _ | .charSet _ | .interval _ _ _ | .absent => rfl
theorem clears_none {S : Sorts} : ∀ vs : List (Val S), (Knowledge.nothing : Knowledge S).clears vs = true
  | [] => rfl
  | v :: vs => by simp only [Knowledge.clears, clear_none v, clears_none vs, Bool.and_self]
end

/-- By the kind of a value, where all Symbols, Numbers and Strings are treated alike. -/
macro "by_value" v:ident hF:ident : tactic => `(tactic| (cases $v:ident <;> first
  | rfl
  | (rcases Filling.Knows.cases $hF _ with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> rfl)))

end Facts
