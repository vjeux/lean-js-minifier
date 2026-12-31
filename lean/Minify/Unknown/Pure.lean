import Minify.Unknown.Records
import Minify.Unknown.Simple

/-!
# Stores that differ in addresses alone

A `Filling` without unknowns is a renaming of addresses. Under one, a value keeps its kind, two values are the same exactly when they were, and
every primitive that follows needs nothing of its arguments (spec 020 FR2, FR8).
-/

namespace Minify

open Ecma Ecma.Machine

section
variable {S : Sorts} {F : Filling S}

theorem Filling.Pure.sym (hF : F.Pure) (r : Ref) : F.val (.sym r) = .sym (F.addr r) := F.val_sym (hF r)

theorem Filling.Pure.key? (hF : F.Pure) (v : Val S) : (F.val v).key? = v.key?.map F.key := by
  cases v <;> first
    | rfl
    | (rw [hF.sym]; rfl)

theorem Filling.Pure.visit (_ : F.Pure) (v : Val S) : (F.val v).visit = v.visit.map (Option.map fun p => (F.val p.1, F.val p.2)) := by
  cases v with
  | rest vs => cases vs <;> rfl
  | interval a n d => cases n <;> rfl
  | sym r =>
    obtain ⟨⟨w, hw⟩, e⟩ := F.val_sym_lang r
    rw [e]
    cases w <;> first
      | (cases hw; done)
      | rfl
  | _ => rfl

theorem Filling.language? (v : Val S) : (F.val v).language? = v.language?.map F.lang := by
  cases h : v.language? with
  | some w =>
    obtain rfl := Val.language?_eq_some.1 h
    exact Val.language?_eq_some.2 rfl
  | none =>
    have hv : v.isLanguageValue = false := by
      unfold Val.language? at h
      split at h
      · cases h
      · assumption
    cases h' : (F.val v).language? with
    | none => rfl
    | some w =>
      have := w.isLanguageValue
      rw [Val.language?_eq_some.1 h', F.isLanguageValue_eq, hv] at this
      cases this

end

variable {M : Model} {F : Filling M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store}

/-! ## The same value (§5.2.8) -/

theorem isSameFlat_eq (hF : F.Pure) (v w : Value M) : isSameFlat (F.val v) (F.val w) = isSameFlat v w := by
  have hb := F.beq_addr
  cases v with
  | prop o k =>
    cases k <;> cases w <;> first
      | rfl
      | (simp only [Filling.val, hF _, isSameFlat]; done)
      | (rename_i k'
         cases k' <;> first
           | rfl
           | (simp only [Filling.val, hF _, isSameFlat, hb]; done))
  | _ =>
    cases w <;> first
      | rfl
      | (simp only [Filling.val, hF _, isSameFlat, hb]; done)

mutual
theorem isSameDeep_eq (hF : F.Pure) : ∀ v w : Value M, isSameDeep (F.val v) (F.val w) = isSameDeep v w
  | .completion t v w, x => by
    cases x with
    | completion t' v' w' => simp only [Filling.val, isSameDeep, isSameDeep_eq hF v v', isSameDeep_eq hF w w']
    | sym r => rw [hF.sym]; rfl
    | _ => rfl
  | .closure a vs, x => by
    cases x with
    | closure b ws => simp only [Filling.val, isSameDeep, areSameDeep_eq hF vs ws]
    | sym r => rw [hF.sym]; rfl
    | _ => rfl
  | .undefined, x | .null, x | .bool _, x | .str _, x | .num _, x | .big _, x | .obj _, x | .math _, x | .enum _, x | .list _, x | .record _, x
  | .alg _, x | .node _ _, x | .text _, x | .real _, x | .charSet _, x | .interval _ _ _, x | .prop _ _, x | .rest _, x | .absent, x => by
    exact isSameFlat_eq hF _ x
  | .sym r, x => by
    have := isSameFlat_eq hF (.sym r) x
    rw [hF.sym] at this ⊢
    exact this
theorem areSameDeep_eq (hF : F.Pure) : ∀ vs ws : List (Value M), areSameDeep (F.vals vs) (F.vals ws) = areSameDeep vs ws
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | v :: vs, w :: ws => by simp only [Filling.vals, areSameDeep, isSameDeep_eq hF v w, areSameDeep_eq hF vs ws]
end

theorem isSame_eq (hF : F.Pure) (v w : Value M) : isSame (F.val v) (F.val w) = isSame v w := by
  cases v with
  | completion t a b => exact isSameDeep_eq hF (.completion t a b) w
  | closure a vs => exact isSameDeep_eq hF (.closure a vs) w
  | sym r => have := isSameFlat_eq hF (.sym r) w; rw [hF.sym] at this ⊢; exact this
  | interval a n d => exact isSameFlat_eq hF (.interval a n d) w
  | rest vs => exact isSameFlat_eq hF (.rest vs) w
  | absent => exact isSameFlat_eq hF .absent w
  | _ => exact isSameFlat_eq hF _ w

theorem isAmong_eq (hF : F.Pure) (v : Value M) : ∀ ws : List (Value M), isAmong (F.val v) (ws.map F.val) = isAmong v ws
  | [] => rfl
  | w :: ws => by simp only [List.map_cons, isAmong, isSame_eq hF, isAmong_eq hF v ws]

theorem hasDuplicates_eq (hF : F.Pure) : ∀ vs : List (Value M), hasDuplicates isSame (vs.map F.val) = hasDuplicates isSame vs
  | [] => rfl
  | v :: vs => by
    simp only [List.map_cons, hasDuplicates, List.any_map, hasDuplicates_eq hF vs]
    rw [show (isSame (F.val v) ∘ F.val) = isSame v from funext fun w => isSame_eq hF v w]

/-! ## Primitives, when no value is unknown -/

/-- A primitive does with other addresses what it did. -/
def Carries (p : Env M → List (Value M) → M.Store → Res M (Value M)) : Prop :=
  ∀ {F : Filling M.toSorts} {R : M.Store → M.Store → Prop} (_ : Fills M F R) (_ : F.Pure) {E : Env M} {σ τ : M.Store} (_ : R σ τ) (args : List (Value M)),
    Alike F R F.val (p E args σ) (p (F.env E) (args.map F.val) τ)

theorem Follows.carries {p : Env M → List (Value M) → M.Store → Res M (Value M)} (h : Follows p) : Carries p :=
  fun hs hF _ _ _ hR args => h hs hR args (hF.known args)

theorem propertyOf_eq (h : Fills M F R) (hF : F.Pure) (hR : R σ τ) (o : Ref) (k : Value M) :
    Prim.propertyOf τ (F.addr o) (F.val k) = (Prim.propertyOf σ o k).map F.property := by
  unfold Prim.propertyOf
  rw [hF.key?]
  cases k.key? with
  | none => rfl
  | some k => exact h.prop o k hR

theorem attributeOf_eq (p : Property M.toSorts) (a : Name) : Prim.attributeOf (F.property p) a = (Prim.attributeOf p a).map F.val := by
  cases p <;>
    (simp only [Filling.property, Prim.attributeOf]
     repeat' split
     all_goals rfl)

namespace Prims

theorem attributeValue : Carries (M := M) Prim.attributeValue := by
  intro F R h hF E σ τ hR args
  rcases args with _ | ⟨v, _ | ⟨w, _ | ⟨x, xs⟩⟩⟩
  · exact .fail hR
  · cases v <;> first | exact .fail hR | (rw [List.map_cons, hF.sym]; exact .fail hR)
  · cases v with
    | prop o k => cases w with
      | enum a =>
        simp only [List.map_cons, List.map_nil, Filling.val, Prim.attributeValue, propertyOf_eq h hF hR]
        cases Prim.propertyOf σ o k with
        | none => exact .fail hR
        | some p =>
          simp only [Option.map_some, attributeOf_eq]
          cases Prim.attributeOf p a with
          | none => exact .fail hR
          | some v => exact .ok hR
      | sym r => simp only [List.map_cons, List.map_nil, hF.sym]; exact .fail hR
      | _ => exact .fail hR
    | sym r => simp only [List.map_cons, List.map_nil, hF.sym]; exact .fail hR
    | _ => exact .fail hR
  · cases v with
    | prop o k => cases w with
      | sym r => simp only [List.map_cons, hF.sym]; exact .fail hR
      | _ => exact .fail hR
    | sym r => simp only [List.map_cons, hF.sym]; exact .fail hR
    | _ => exact .fail hR

end Prims

end Minify
