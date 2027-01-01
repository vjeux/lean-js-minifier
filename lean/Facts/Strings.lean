import Facts.Lists

/-!
# More primitives on Strings and source text, with unknowns

Those that read a List of Strings or of octets, or ask the parser. An unknown in such a List stops the run (spec 020 FR8).
-/

namespace Facts

open Ecma Ecma.Machine

variable {M : Model} {F : Filling M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store}

/-! ## Lists of Strings -/

/-- The Strings that a List holds are no unknowns. -/
theorem strings?_sound : ∀ {vs : List (Value M)} {ss : List M.Str}, Prim.strings? vs = some ss → vs.map F.val = vs
  | [], _, _ => rfl
  | v :: vs, ss, h => by
    cases v with
    | str s =>
      simp only [Prim.strings?] at h
      split at h
      · next hs => rw [List.map_cons, strings?_sound hs]; rfl
      · cases h
    | _ => cases h

theorem joined_alike (hR : R σ τ) (ss : List M.Str) : Alike F R F.val (Prim.joined ss σ : Res M (Value M)) (Prim.joined ss τ) := by
  unfold Prim.joined
  split
  · exact .ok hR
  · exact .fail

theorem insertByKey_map (k : List Nat) (v : Value M) : ∀ ws : List (List Nat × Value M),
    Prim.insertByKey k (F.val v) (ws.map fun p => (p.1, F.val p.2)) = (Prim.insertByKey k v ws).map fun p => (p.1, F.val p.2)
  | [] => rfl
  | (j, w) :: ws => by
    simp only [List.map_cons, Prim.insertByKey, insertByKey_map k v ws]
    split <;> rfl

theorem sortStrings_sound : ∀ (vs : List (Value M)) (sorted : List (List Nat × Value M)) {ws : List (Value M)}, Prim.sortStrings vs sorted = some ws →
    Prim.sortStrings (vs.map F.val) (sorted.map fun p => (p.1, F.val p.2)) = some (ws.map F.val)
  | [], sorted, ws, h => by
    cases h
    simp only [List.map_nil, Prim.sortStrings, List.map_map, Option.some.injEq]
    rfl
  | v :: vs, sorted, ws, h => by
    cases v with
    | str s =>
      have := sortStrings_sound vs _ h
      rw [← insertByKey_map] at this
      exact this
    | _ => cases h

/-! ## Digits, code points and repetitions -/

theorem hexOf_alike (hR : R σ τ) (a : Nat) (args : List (Value M)) : Alike F R F.val (Prim.hexOf a args σ) (Prim.hexOf a (args.map F.val) τ) := by
  unfold Prim.hexOf
  split
  · exact newString_alike hR _
  · exact .fail

theorem cycleWithin_alike (hR : R σ τ) (s : M.Str) (n total : Nat) : Alike F R F.val (Prim.cycleWithin s n total σ) (Prim.cycleWithin s n total τ) := by
  unfold Prim.cycleWithin
  split
  · exact .ok hR
  · exact .fail
  · exact .fail

theorem mapCodePoints_alike (h : Fills M F R) (hR : R σ τ) (f : List Nat → List Nat) {args : List (Value M)} (hk : Known F args) :
    Alike F R F.val (Prim.mapCodePoints f args σ) (Prim.mapCodePoints f (args.map F.val) τ) := by
  unfold Prim.mapCodePoints
  split
  · simp only [List.map_cons, List.map_nil, codePointsVal_eq h hR hk.head]
    split
    · exact newNats_alike h hR _
    · exact .fail
  · exact .fail

namespace Prims

theorem join : Follows (M := M) Prim.join := by
  intro F R h E σ τ hR args hk
  unfold Prim.join
  split
  · next r separator =>
    simp only [List.map_cons, List.map_nil, Filling.val, h.elems r hR]
    split
    · next ss hs => rw [strings?_sound hs, hs]; exact joined_alike hR _
    · exact .fail
  · next r u =>
    simp only [List.map_cons, List.map_nil, Filling.val, h.elems r hR]
    split
    · next ss hs => rw [strings?_sound hs, hs]; exact joined_alike hR _
    · exact .fail
  · exact .fail

theorem sortedStrings : Follows (M := M) Prim.sortedStrings := by
  intro F R h E σ τ hR args hk
  unfold Prim.sortedStrings
  split
  · next r =>
    simp only [List.map_cons, List.map_nil, Filling.val, h.elems r hR]
    split
    · next vs hs =>
      have := sortStrings_sound (F := F) _ _ hs
      rw [List.map_nil] at this
      rw [this]
      exact newList_alike h hR _
    · exact .fail
  · exact .fail

theorem lowercaseHex : Follows (M := M) Prim.lowercaseHex := fun _ _ _ _ hR args _ => hexOf_alike hR _ args
theorem uppercaseHex : Follows (M := M) Prim.uppercaseHex := fun _ _ _ _ hR args _ => hexOf_alike hR _ args
theorem toLowercase : Follows (M := M) Prim.toLowercase := fun h _ _ _ hR _ hk => mapCodePoints_alike h hR _ hk
theorem toUppercase : Follows (M := M) Prim.toUppercase := fun h _ _ _ hR _ hk => mapCodePoints_alike h hR _ hk

theorem codePointCount : Follows (M := M) Prim.codePointCount := by
  intro F R h E σ τ hR args hk
  unfold Prim.codePointCount
  split
  · simp only [List.map_cons, List.map_nil, codePointsVal_eq h hR hk.head]
    split
    · exact .ok hR
    · exact .fail
  · exact .fail

theorem utf8Encode : Follows (M := M) Prim.utf8Encode := by
  intro F R h E σ τ hR args hk
  unfold Prim.utf8Encode
  split
  · exact newNats_alike h hR _
  · exact .fail

theorem utf8Decode : Follows (M := M) Prim.utf8Decode := by
  intro F R h E σ τ hR args hk
  unfold Prim.utf8Decode
  split
  · next r =>
    simp only [List.map_cons, List.map_nil, Filling.val, h.elems r hR, unitsOfVals_eq]
    split
    · split
      · exact .ok hR
      · exact .fail
    · exact .fail
  · exact .fail

theorem cycle : Follows (M := M) Prim.cycle := by
  intro F R h E σ τ hR args hk
  unfold Prim.cycle
  split
  · exact cycleWithin_alike hR ..
  · exact cycleWithin_alike hR ..
  · exact .fail

theorem normalize : Follows (M := M) Prim.normalize := by
  intro F R h E σ τ hR args hk
  unfold Prim.normalize
  split
  · simp only [List.map_cons, List.map_nil, Filling.val]
    split
    · exact newString_alike hR _
    · exact .fail
  · exact .fail

theorem longestPrefix : Follows (M := M) Prim.longestPrefix := by
  intro F R h E σ τ hR args hk
  unfold Prim.longestPrefix
  split
  · next v nt =>
    simp only [List.map_cons, List.map_nil, show F.val (.enum nt : Value M) = .enum nt from rfl, codePointsVal_eq h hR hk.head, Filling.env_prog]
    split
    · split
      · exact .ok hR
      · exact .ok hR
      · exact .fail
    · exact .fail
  · exact .fail

end Prims

end Facts
