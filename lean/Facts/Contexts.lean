import Facts.Lists

/-!
# More primitives on Records and execution contexts, with unknowns

And those that ask the implementation, and those that stop every run, since lowering turns them into something else or nobody has written them yet (spec 020 FR8).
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

/-! ## What the implementation is asked for -/

/-- An answer of the implementation, as a result; `other` is what comes of none. -/
def ofAnswer (other : Res M (Value M)) (σ : M.Store) : Option (Except Name (Value M × M.Store)) → Res M (Value M)
  | some (.ok (v, σ)) => .ok v σ
  | some (.error what) => .fail (.unsupported what) σ
  | none => other

theorem ofAnswer_alike {x y : Option (Except Name (Value M × M.Store))} (ha : AnswerFilled F R x y) {a b : Res M (Value M)} (hn : Alike F R F.val a b) :
    Alike F R F.val (ofAnswer a σ x) (ofAnswer b τ y) := by
  cases ha with
  | none => exact hn
  | ok hR => exact .ok hR
  | error => exact .fail

theorem askedField_alike (h : Fills M F R) (hR : R σ τ) (record f : Name) : Alike F R F.val (Prim.askedField record f σ) (Prim.askedField record f τ) := by
  have is (ρ : M.Store) : Prim.askedField record f ρ = ofAnswer (.fail (.unsupported record) ρ) ρ (M.implementation record [.enum f] ρ) := by
    unfold Prim.askedField ofAnswer
    rcases M.implementation record [.enum f] ρ with _ | _ | ⟨_, _⟩ <;> rfl
  rw [is, is]
  exact ofAnswer_alike (h.implementation record [.enum f] hR fun v hv => by rw [List.mem_singleton.1 hv]; rfl) .fail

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

/-- "the field named" by a value, which the Record has, or the implementation has in its place. -/
theorem fieldNamed : Follows (M := M) Prim.fieldNamed := by
  intro F R h E σ τ hR args hk
  unfold Prim.fieldNamed
  split
  · next v n =>
    simp only [List.map_cons, List.map_nil, fieldNameOf_eq hk.head hk.tail.head]
    cases Prim.fieldNameOf v n with
    | none => exact .fail
    | some p =>
      obtain ⟨r, f⟩ := p
      simp only [Option.map_some, h.field r _ hR]
      generalize M.field σ r f = u, M.field σ r Prim.askedBy = w
      cases u with
      | absent => cases w <;> first
        | exact .fail
        | exact askedField_alike h hR _ f
      | sym s =>
        have := Alike.ok (F := F) (to := F.val) (a := (.sym s : Value M)) hR
        obtain ⟨⟨u, hu⟩, e⟩ := F.val_sym_lang s
        rw [e] at this ⊢
        cases u <;> first
          | (cases hu; done)
          | exact this
      | _ => exact .ok hR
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

/-- What the implementation is asked for by the name of the primitive. -/
theorem asked {name : Name} : Follows (M := M) (Prim.asked name) := by
  intro F R h E σ τ hR args hk
  have is (E : Env M) (args : List (Value M)) (ρ : M.Store) : Prim.asked name E args ρ = ofAnswer (.fail (.unsupported name) ρ) ρ (M.implementation name args ρ) := by
    unfold Prim.asked ofAnswer
    rcases M.implementation name args ρ with _ | _ | ⟨_, _⟩ <;> rfl
  rw [is, is]
  exact ofAnswer_alike (h.implementation name args hR hk) .fail

/-- The name of the time zone of the environment: that of UTC when the implementation has no other. -/
theorem timeZoneName : Follows (M := M) Prim.timeZoneName := by
  intro F R h E σ τ hR args hk
  cases args with
  | nil =>
    have is (E : Env M) (ρ : M.Store) : Prim.timeZoneName E [] ρ = ofAnswer (.ok (.str (M.strLit M.utcName)) ρ) ρ (M.implementation n%"timeZoneName" [] ρ) := by
      unfold Prim.timeZoneName ofAnswer
      simp only
      rcases M.implementation n%"timeZoneName" [] ρ with _ | _ | ⟨_, _⟩ <;> rfl
    rw [List.map_nil, is, is]
    exact ofAnswer_alike (h.implementation _ [] hR fun _ hv => by cases hv) (.ok hR)
  | cons v vs => exact .fail

end Prims

end Facts
