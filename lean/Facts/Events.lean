import Facts.Evaluate

/-!
# Memory events

What the events of an agent say of each other (§29), where the store has unknowns. An event is made of numbers, enums and Records of the specification, so none of
what is asked of it is an unknown; only the bytes that are written can come from outside, and they are only passed on (spec 020 FR8).
-/

namespace Facts

open Ecma Ecma.Machine Ecma.Notation

variable {M : Model} {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store}

/-! ## What an event says -/

/-- No unknown is a natural number. -/
theorem natsOf_eq : ∀ vs : List (Value M), natsOf (vs.map F.val) = natsOf vs
  | [] => rfl
  | v :: vs => by
    cases v with
    | math a => cases a with
      | int n => cases n with
        | ofNat n => simp only [List.map_cons, Filling.val, natsOf, natsOf_eq vs]
        | negSucc n => rfl
      | _ => rfl
    | sym r =>
      obtain ⟨⟨w, hw⟩, e⟩ := F.val_sym_lang r
      rw [List.map_cons, e]
      cases w <;> first
        | (cases hw; done)
        | rfl
    | _ => rfl

theorem seenOf_eq (hF : F.Knows K) (v : Value M) : Memory.seenOf (F.val v) = Memory.seenOf v := by
  cases v with
  | rest vs => simp only [Filling.val, Memory.seenOf, F.vals_eq, natsOf_eq]
  | sym r => rcases hF.cases r with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> rfl
  | _ => rfl

theorem natOf_eq (hF : F.Knows K) (v : Value M) : Memory.natOf (F.val v) = Memory.natOf v := by by_value v hF

theorem val_seenVal (ns : List Nat) : F.val (Memory.seenVal ns) = Memory.seenVal ns := by
  simp only [Memory.seenVal, Filling.val, F.vals_eq, List.map_map]
  rfl

theorem accessOf_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (e : Ref) : Memory.accessOf τ (F.addr e) = Memory.accessOf σ e := by
  simp only [Memory.accessOf, h.field e _ hR, natOf_eq hF, seenOf_eq hF]
  congr 1
  generalize M.field σ e n%"Order" = v
  by_value v hF

theorem kindOf_eq (h : Fills M F R) (hR : R σ τ) (e : Ref) : Memory.kindOf τ (F.addr e) = Memory.kindOf σ e := by
  unfold Memory.kindOf
  rw [h.kind e hR]

/-! ## The writes of a byte -/

theorem writesOf_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (writes : Ref) (i : Nat) :
    Memory.writesOf τ (F.addr writes) i = (Memory.writesOf σ writes i).map F.val := by
  unfold Memory.writesOf
  rw [h.elem writes i hR]
  cases M.elem σ writes i with
  | none => rfl
  | some v => cases v with
    | rest es => exact F.vals_eq es
    | sym r => simp only [Option.map_some]; rcases hF.cases r with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> rfl
    | _ => rfl

theorem readBytes_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (writes : Ref) (e : Memory.Access) : ∀ (n i : Nat) (seen : List Nat),
    Memory.readBytes τ (F.addr writes) e n i seen = Memory.readBytes σ writes e n i seen
  | 0, _, _ => rfl
  | n + 1, i, seen => by
    simp only [Memory.readBytes, writesOf_eq h hF hR, readBytes_eq h hF hR writes e n]
    cases Memory.writesOf σ writes i with
    | nil => rfl
    | cons v vs => cases v with
      | record w => simp only [List.map_cons, Filling.val, accessOf_eq h hF hR]
      | sym r => simp only [List.map_cons]; rcases hF.cases r with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e]
      | _ => rfl

theorem stillLast_eq (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (e : Memory.Access) (seen : List Nat) : ∀ vs : List (Value M),
    Memory.stillLast τ e seen (vs.map F.val) = (Memory.stillLast σ e seen vs).map (List.map F.val)
  | [] => rfl
  | v :: vs => by
    cases v with
    | record w =>
      simp only [List.map_cons, Filling.val, Memory.stillLast, accessOf_eq h hF hR, stillLast_eq h hF hR e seen vs]
      cases (Memory.accessOf σ w).isBefore e.agent seen <;> cases e.races (Memory.accessOf σ w) <;> cases e.standsFor (Memory.accessOf σ w) <;>
        cases Memory.stillLast σ e seen vs <;> rfl
    | sym r => rw [List.map_cons]; rcases hF.cases r with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> rfl
    | _ => rfl

/-! ## What an event leaves in the store -/

theorem storeElems_keeps (h : Fills M F R) (r : Ref) : ∀ (i : Nat) (vs : List (Value M)) {σ τ : M.Store}, R σ τ →
    R (Memory.storeElems r i vs σ) (Memory.storeElems (F.addr r) i (vs.map F.val) τ)
  | _, [], _, _, hR => hR
  | i, v :: vs, _, _, hR => storeElems_keeps h r (i + 1) vs (h.setElem r i v hR)

theorem follow_keeps (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (record : Ref) (before : List Nat) :
    R (Memory.follow record before σ) (Memory.follow (F.addr record) before τ) := by
  have := h.setField record n%"Seen" (Memory.seenVal (Memory.join (Memory.seenOf (M.field σ record n%"Seen")) before)) hR
  rw [val_seenVal] at this
  unfold Memory.follow
  rw [h.field record _ hR, seenOf_eq hF]
  exact this

/-- When the first operation gives a store, the second gives that store with its unknowns filled in. -/
def StoresAlike {ε : Type} (R : M.Store → M.Store → Prop) (x y : Except ε M.Store) : Prop := ∀ σ, x = .ok σ → ∃ τ, y = .ok τ ∧ R σ τ

theorem writeBytes_keeps (h : Fills M F R) (hF : F.Knows K) (r writes : Ref) (e : Memory.Access) (seen : List Nat) : ∀ (n i : Nat) {σ τ σ' : M.Store}, R σ τ →
    Memory.writeBytes r writes e seen n i σ = some σ' → ∃ τ', Memory.writeBytes (F.addr r) (F.addr writes) e seen n i τ = some τ' ∧ R σ' τ'
  | 0, _, _, τ, _, hR, hw => by cases hw; exact ⟨τ, rfl, hR⟩
  | n + 1, i, σ, τ, σ', hR, hw => by
    unfold Memory.writeBytes at hw ⊢
    rw [writesOf_eq h hF hR, stillLast_eq h hF hR]
    revert hw
    cases Memory.stillLast σ e seen (Memory.writesOf σ writes i) with
    | none => intro hw; cases hw
    | some vs =>
      intro hw
      have := h.setElem writes i (.rest (.record r :: vs)) hR
      simp only [Filling.val, Filling.vals, F.vals_eq] at this
      exact writeBytes_keeps h hF r writes e seen n (i + 1) this hw

/-- The store when an event has its place among those of its agent, before it takes effect. -/
def placed (record events e : Ref) (σ : M.Store) : M.Store :=
  let σ := M.setField σ e n%"Index" (M.field σ record n%"Index")
  let σ := M.setField σ e n%"Position" (Prim.nat (M.length σ events))
  M.push σ events (.record e)

theorem placed_keeps (h : Fills M F R) (hR : R σ τ) (record events e : Ref) :
    R (placed record events e σ) (placed (F.addr record) (F.addr events) (F.addr e) τ) := by
  have h₁ := h.setField e n%"Index" (M.field σ record n%"Index") hR
  simp only [placed, h.field record _ hR, h.length events h₁]
  exact h.push events (.record e) (h.setField e n%"Position" (Prim.nat _) h₁)

/-- The store when an event and its agent have what the agent has seen. -/
def informed (record e : Ref) (seen : List Nat) (σ : M.Store) : M.Store :=
  M.setField (M.setField σ e n%"Seen" (Memory.seenVal seen)) record n%"Seen" (Memory.seenVal seen)

theorem informed_keeps (h : Fills M F R) (hR : R σ τ) (record e : Ref) (seen : List Nat) :
    R (informed record e seen σ) (informed (F.addr record) (F.addr e) seen τ) := by
  have := h.setField record n%"Seen" (Memory.seenVal seen) (h.setField e n%"Seen" (Memory.seenVal seen) hR)
  rwa [val_seenVal] at this

/-- What an event does that has its place, when its agent has seen so much before it (`Memory.add`). -/
def effect (record e : Ref) (seen : List Nat) (σ : M.Store) : Except Fault M.Store :=
  match Memory.kindOf σ e, M.field σ e n%"Block" with
  | (reads, writes), .record block => match M.field σ block n%"Writes" with
    | .list ws =>
      match Nat.ble ((Memory.accessOf σ e).start + (Memory.accessOf σ e).size) (M.length σ block), (match reads with
        | true => Memory.readBytes σ ws (Memory.accessOf σ e) (Memory.accessOf σ e).size (Memory.accessOf σ e).start seen
        | false => some seen) with
      | false, _ => .error (.stuck n%"block index")
      | _, none => .error (.unsupported n%"data race")
      | true, some seen => match writes with
        | false => .ok (informed record e seen σ)
        | true => match Memory.writeBytes e ws (Memory.accessOf σ e) seen (Memory.accessOf σ e).size (Memory.accessOf σ e).start σ, M.field σ e n%"Payload", reads with
          | some σ', .list payload, false => .ok (informed record e seen (Memory.storeElems block (Memory.accessOf σ e).start (M.elems σ' payload) σ'))
          | some σ', _, true => .ok (informed record e seen σ')
          | none, _, _ => .error (.unsupported n%"data race")
          | _, _, _ => .error (.stuck n%"Payload")
    | _ => .error (.stuck n%"Writes")
  | _, _ => .ok (informed record e seen σ)

theorem add_eq (record events e : Ref) (σ : M.Store) :
    Memory.add record events e σ = effect record e (Memory.seenOf (M.field σ record n%"Seen")) (placed record events e σ) := rfl

theorem effect_alike (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (record e : Ref) (seen : List Nat) :
    StoresAlike R (effect record e seen σ) (effect (F.addr record) (F.addr e) seen τ) := by
  intro σ' hw
  unfold effect at hw ⊢
  rw [kindOf_eq h hR, accessOf_eq h hF hR, h.field e _ hR, h.field e _ hR]
  revert hw
  generalize Memory.accessOf σ e = a, M.field σ e n%"Payload" = p
  obtain ⟨reads, writes⟩ := Memory.kindOf σ e
  cases M.field σ e n%"Block" with
  | record block =>
    simp only [Filling.val, h.field block _ hR]
    cases M.field σ block n%"Writes" with
    | list ws =>
      simp only [Filling.val, h.length block hR, readBytes_eq h hF hR]
      cases Nat.ble (a.start + a.size) (M.length σ block) with
      | false => intro hw; cases hw
      | true =>
        generalize (match reads with | true => Memory.readBytes σ ws a a.size a.start seen | false => some seen) = heard
        cases heard with
        | none => intro hw; cases hw
        | some seen => cases writes with
          | false => intro hw; cases hw; exact ⟨_, rfl, informed_keeps h hR record e seen⟩
          | true =>
            simp only
            cases hb : Memory.writeBytes e ws a seen a.size a.start σ with
            | none => intro hw; cases hw
            | some σ₁ =>
              obtain ⟨τ₁, ht, hR₁⟩ := writeBytes_keeps h hF e ws a seen a.size a.start hR hb
              rw [ht]
              cases reads with
              | true =>
                intro hw
                have hw : (.ok (informed record e seen σ₁) : Except Fault M.Store) = .ok σ' := by cases p <;> exact hw
                cases hw
                refine ⟨informed (F.addr record) (F.addr e) seen τ₁, ?_, informed_keeps h hR₁ record e seen⟩
                cases F.val p <;> rfl
              | false => cases p with
                | list payload =>
                  intro hw; cases hw
                  refine ⟨_, rfl, ?_⟩
                  rw [h.elems payload hR₁]
                  exact informed_keeps h (storeElems_keeps h block a.start _ hR₁) record e seen
                | _ => intro hw; cases hw
    | _ => intro hw; cases hw
  | sym r =>
    intro hw; cases hw
    refine ⟨informed (F.addr record) (F.addr e) seen τ, ?_, informed_keeps h hR record e seen⟩
    rcases hF.cases r with e' | ⟨_, e'⟩ | ⟨_, e'⟩ <;> rw [e']
  | _ => intro hw; cases hw; exact ⟨_, rfl, informed_keeps h hR record e seen⟩

/-- spec 020 FR8: an event takes effect with unknowns as it does with the values in their place. -/
theorem add_alike (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (record events e : Ref) :
    StoresAlike R (Memory.add record events e σ) (Memory.add (F.addr record) (F.addr events) (F.addr e) τ) := by
  rw [add_eq, add_eq, h.field record _ hR, seenOf_eq hF]
  exact effect_alike h hF (placed_keeps h hR record events e) record e _

end Facts
