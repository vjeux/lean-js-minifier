import Facts.Lists

/-!
# More primitives on Records and execution contexts, with unknowns

And those that lowering turns into something else, or that nobody has written yet: these stop every run (spec 020 FR8).
-/

namespace Facts

open Ecma Ecma.Machine

variable {M : Model} {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store}

/-! ## The execution context stack -/

theorem keptContexts_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (cs : List Ref) : Prim.keptContexts τ (cs.map F.addr) = (Prim.keptContexts σ cs).map F.addr := by
  unfold Prim.keptContexts
  rw [List.filter_map]
  refine congrArg (fun p => (cs.filter p).map F.addr) (funext fun c => ?_)
  simp only [Function.comp, h.field c _ hR]
  generalize M.field σ c n%"discarded" = v
  by_value v hF

theorem scriptContext_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) : ∀ cs : List Ref, Prim.scriptContext τ (cs.map F.addr) = F.val (Prim.scriptContext σ cs)
  | [] => rfl
  | c :: cs => by
    have ih := scriptContext_eq h hF hR cs
    simp only [List.map_cons, Prim.scriptContext, h.field c _ hR]
    generalize M.field σ c n%"ScriptOrModule" = v
    cases v with
    | null => exact ih
    | absent => exact ih
    | sym r => rcases hF.cases r with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> rfl
    | _ => rfl

/-! ## Fields by a computed name -/

theorem fieldName_eq {v : Value M} (hv : F.isUnknown v = false) : Prim.fieldName (F.val v) = Prim.fieldName v := by
  cases v with
  | sym r => rw [F.val_known hv]; rfl
  | _ => rfl

theorem fieldNameOf_eq {v n : Value M} (hv : F.isUnknown v = false) (hn : F.isUnknown n = false) :
    Prim.fieldNameOf (F.val v) (F.val n) = (Prim.fieldNameOf v n).map fun p => (F.addr p.1, p.2) := by
  unfold Prim.fieldNameOf
  rw [fieldName_eq hn]
  cases Prim.fieldName n <;> cases v <;> first
    | rfl
    | (rw [F.val_known hv]; rfl)

/-- Whether a field with a computed name is there. Where it isn't, the implementation may be asked for it, and of what that answers nothing is known here. -/
def hasNamedField : Check M := fun _ _ args σ => match args with
  | [v, n] => match Prim.fieldNameOf v n with
    | some (r, f) => !(M.field σ r f).isAbsent
    | none => true
  | _ => true

theorem fieldNamed_there {E : Env M} {v n : Value M} {r : Ref} {f : Name} (hn : Prim.fieldNameOf v n = some (r, f)) (hf : M.field σ r f ≠ .absent) :
    Prim.fieldNamed E [v, n] σ = .ok (M.field σ r f) σ := by
  simp only [Prim.fieldNamed, hn]
  revert hf
  generalize M.field σ r f = u
  intro hf
  cases u <;> first
    | rfl
    | exact absurd rfl hf

/-! ## Cells of a FinalizationRegistry -/

theorem emptyCell_eq (h : Fills M F R) (hR : R σ τ) : ∀ cs : List (Value M), Prim.emptyCell τ (cs.map F.val) = (Prim.emptyCell σ cs).map F.val
  | [] => rfl
  | c :: cs => by
    have ih := emptyCell_eq h hR cs
    cases c with
    | record r =>
      simp only [List.map_cons, Filling.val, Prim.emptyCell, h.field r _ hR]
      generalize M.field σ r n%"WeakRefTarget" = v
      cases v with
      | enum e =>
        simp only [Filling.val]
        cases Nat.beq e n%"empty" with
        | true => rfl
        | false => exact ih
      | sym r =>
        obtain ⟨⟨w, hw⟩, e⟩ := F.val_sym_lang r
        rw [e]
        cases w <;> first
          | (cases hw; done)
          | exact ih
      | _ => exact ih
    | sym r =>
      obtain ⟨⟨w, hw⟩, e⟩ := F.val_sym_lang r
      rw [List.map_cons, e]
      cases w <;> first
        | (cases hw; done)
        | exact ih
    | _ => exact ih

namespace Prims

theorem indirection : Follows (M := M) Prim.indirection := by
  intro F R h E σ τ hR args hk
  unfold Prim.indirection
  split
  · next env n =>
    simp only [List.map_cons, List.map_nil, Filling.val, h.binding env n hR]
    cases M.binding σ env n with
    | none => exact .fail
    | some b => cases b with
      | indirect m n => exact newList_alike h hR [m, .str n]
      | _ => exact .fail
  · exact .fail

theorem executionContexts : Carries (M := M) Prim.executionContexts := by
  intro F K R h hF E σ τ hR args hc
  unfold Prim.executionContexts
  split
  · simp only [List.map_nil, Filling.env, keptContexts_eq h hF hR]
    have := newList_alike h hR ((Prim.keptContexts σ E.context).map .record)
    rw [List.map_map] at this ⊢
    exact this
  · exact .fail

theorem topScriptContext : Carries (M := M) Prim.topScriptContext := by
  intro F K R h hF E σ τ hR args hc
  unfold Prim.topScriptContext
  split
  · simp only [List.map_nil, Filling.env, scriptContext_eq h hF hR]
    exact .ok hR
  · exact .fail

theorem activeFunction : Follows (M := M) Prim.activeFunction := by
  intro F R h E σ τ hR args hk
  obtain ⟨P, callers, cx, ag⟩ := E
  cases cx with
  | nil => cases args <;> exact .fail
  | cons c cs => cases args with
    | nil => exact fieldOf_alike h hR c _
    | cons v vs => exact .fail

theorem seenAsCaller : Follows (M := M) Prim.seenAsCaller := by
  intro F R h E σ τ hR args hk
  unfold Prim.seenAsCaller
  split
  · simp only [List.map_cons, List.map_nil, Filling.val]
    split <;> exact .ok hR
  · next f =>
    simp only [List.map_cons, List.map_nil, Filling.val, h.field f _ hR]
    generalize M.field σ f n%"Behaviour" = v
    cases v with
    | alg a => simp only [Filling.val]; split <;> first | exact .ok hR | exact .ok (a := Val.obj f) hR
    | closure a vs => simp only [Filling.val]; split <;> first | exact .ok hR | exact .ok (a := Val.obj f) hR
    | _ => exact .fail
  · exact .fail

/-- spec 025 FR2: "the field named" by a value, when the Record itself has it. -/
theorem fieldNamed : CarriesIf (M := M) hasNamedField Prim.fieldNamed := by
  intro F K R h hF E σ τ hR args hc hs
  have hk := hF.of_clears hc
  rcases args with _ | ⟨v, _ | ⟨n, _ | ⟨w, ws⟩⟩⟩
  · exact .fail
  · exact .fail
  · have he := fieldNameOf_eq hk.head hk.tail.head
    cases hn : Prim.fieldNameOf v n with
    | none => simp only [Prim.fieldNamed, hn]; exact .fail
    | some p =>
      obtain ⟨r, f⟩ := p
      simp only [hasNamedField, hn, Bool.not_eq_true'] at hs
      have hf : M.field σ r f ≠ .absent := fun e => by rw [e] at hs; cases hs
      have hf' : M.field τ (F.addr r) f ≠ .absent := fun e => hf ((F.val_absent_iff _).1 ((h.field r f hR).symm.trans e))
      rw [fieldNamed_there hn hf, List.map_cons, List.map_cons, List.map_nil, fieldNamed_there (he.trans (by rw [hn]; rfl)) hf', h.field r f hR]
      exact .ok hR
  · exact .fail

theorem anyEmptyCell : Follows (M := M) Prim.anyEmptyCell := by
  intro F R h E σ τ hR args hk
  unfold Prim.anyEmptyCell
  split
  · next r =>
    simp only [List.map_cons, List.map_nil, Filling.val, h.elems r hR, emptyCell_eq h hR]
    cases Prim.emptyCell σ (M.elems σ r) with
    | none => exact .fail
    | some c => exact .ok hR
  · exact .fail

/-- Lowering turns these into calls, so none of them runs. -/
theorem lowered : Follows (M := M) Prim.lowered := fun _ _ _ _ _ _ _ => .fail

/-- Nobody has written these yet. -/
theorem notYet {name : Name} : Follows (M := M) (Prim.notYet name) := fun _ _ _ _ _ _ _ => .fail

end Prims

end Facts
