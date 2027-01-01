import EcmaEngine.Answers
import Facts.Filling

/-!
# The store with its unknowns filled in

`Fills F R` says what the proofs about primitives need of a model: a relation `R` between a store with unknowns and one
where they are filled in, that every operation of the model keeps, and that says what each operation reads. `Filled` is that
relation for lean-web's exact store, and `fills_of` the proof, when what the implementation answers goes along, too (`Facts.Answers`).
-/

namespace Facts

open Ecma Ecma.Machine

/-- What an implementation answers (`Ops.implementation`) beside what it answers with the unknowns filled in: the value and the store go along, where there is no answer there is
none, and where something is missing the same is. -/
inductive AnswerFilled {S : Sorts} {Store : Type} (F : Filling S) (R : Store → Store → Prop) :
    Option (Except Name (Val S × Store)) → Option (Except Name (Val S × Store)) → Prop where
  | none : AnswerFilled F R .none .none
  | ok {v : Val S} {σ τ : Store} (h : R σ τ) : AnswerFilled F R (.some (.ok (v, σ))) (.some (.ok (F.val v, τ)))
  | error {what : Name} : AnswerFilled F R (.some (.error what)) (.some (.error what))

/-- What the operations of a model do with unknowns: `R σ τ` when `τ` is `σ` with its unknowns filled in, each cell at the
address where it really is. What the implementation is asked goes along, too, when no argument is an unknown. -/
structure Fills (M : Model) (F : Filling M.toSorts) (R : M.Store → M.Store → Prop) : Prop where
  kind : ∀ {σ τ} r, R σ τ → M.kind τ (F.addr r) = M.kind σ r
  field : ∀ {σ τ} r f, R σ τ → M.field τ (F.addr r) f = F.val (M.field σ r f)
  fields : ∀ {σ τ} r, R σ τ → M.fields τ (F.addr r) = F.fields (M.fields σ r)
  elems : ∀ {σ τ} r, R σ τ → M.elems τ (F.addr r) = (M.elems σ r).map F.val
  prop : ∀ {σ τ} r k, R σ τ → M.prop τ (F.addr r) (F.key k) = (M.prop σ r k).map F.property
  propKeys : ∀ {σ τ} r, R σ τ → M.propKeys τ (F.addr r) = (M.propKeys σ r).map F.key
  props : ∀ {σ τ} r, R σ τ → M.props τ (F.addr r) = (M.props σ r).map fun p => (F.key p.1, F.property p.2)
  binding : ∀ {σ τ} r n, R σ τ → M.binding τ (F.addr r) n = (M.binding σ r n).map F.binding
  bindings : ∀ {σ τ} r, R σ τ → M.bindings τ (F.addr r) = (M.bindings σ r).map fun p => (p.1, F.binding p.2)
  suspended : ∀ {σ τ} r, R σ τ → M.suspended τ (F.addr r) = (M.suspended σ r).map F.frame
  alloc_ref : ∀ {σ τ} k fs, R σ τ → (M.alloc τ k (F.fields fs)).1 = F.addr (M.alloc σ k fs).1
  alloc : ∀ {σ τ} k fs, R σ τ → R (M.alloc σ k fs).2 (M.alloc τ k (F.fields fs)).2
  setField : ∀ {σ τ} r f v, R σ τ → R (M.setField σ r f v) (M.setField τ (F.addr r) f (F.val v))
  setElems : ∀ {σ τ} r vs, R σ τ → R (M.setElems σ r vs) (M.setElems τ (F.addr r) (vs.map F.val))
  extend : ∀ {σ τ} r other vs, R σ τ → R (M.extend σ r other vs) (M.extend τ (F.addr r) (F.addr other) (vs.map F.val))
  setElem : ∀ {σ τ} r i v, R σ τ → R (M.setElem σ r i v) (M.setElem τ (F.addr r) i (F.val v))
  push : ∀ {σ τ} r v, R σ τ → R (M.push σ r v) (M.push τ (F.addr r) (F.val v))
  removeFirst : ∀ {σ τ} r, R σ τ → R (M.removeFirst σ r) (M.removeFirst τ (F.addr r))
  setProp : ∀ {σ τ} r k p, R σ τ → R (M.setProp σ r k p) (M.setProp τ (F.addr r) (F.key k) (F.property p))
  removeProp : ∀ {σ τ} r k, R σ τ → R (M.removeProp σ r k) (M.removeProp τ (F.addr r) (F.key k))
  setBinding : ∀ {σ τ} r n b, R σ τ → R (M.setBinding σ r n b) (M.setBinding τ (F.addr r) n (F.binding b))
  removeBinding : ∀ {σ τ} r n, R σ τ → R (M.removeBinding σ r n) (M.removeBinding τ (F.addr r) n)
  setSuspended : ∀ {σ τ} r fs, R σ τ → R (M.setSuspended σ r fs) (M.setSuspended τ (F.addr r) (fs.map F.frame))
  implementation : ∀ {σ τ} what args, R σ τ → (∀ v ∈ args, F.isUnknown v = false) → AnswerFilled F R (M.implementation what args σ) (M.implementation what (args.map F.val) τ)

theorem foldl_keeps {Store β γ : Type} {R : Store → Store → Prop} {f : Store → β → Store} {g : Store → γ → Store} {to : β → γ}
    (hf : ∀ {σ τ} b, R σ τ → R (f σ b) (g τ (to b))) : ∀ (bs : List β) {σ τ : Store}, R σ τ → R (bs.foldl f σ) ((bs.map to).foldl g τ)
  | [], _, _, hR => hR
  | b :: bs, _, _, hR => foldl_keeps hf bs (hf b hR)

namespace Fills

variable {M : Model} {F : Filling M.toSorts} {R : M.Store → M.Store → Prop} (h : Fills M F R)
include h

theorem length {σ τ : M.Store} (r : Ref) (hR : R σ τ) : M.length τ (F.addr r) = M.length σ r := by
  rw [M.laws.length_eq, M.laws.length_eq, h.elems r hR, List.length_map]

theorem elem {σ τ : M.Store} (r : Ref) (i : Nat) (hR : R σ τ) : M.elem τ (F.addr r) i = (M.elem σ r i).map F.val := by
  rw [M.laws.elem_eq, M.laws.elem_eq, h.elems r hR, List.getElem?_map]

theorem setFields {σ τ : M.Store} (r : Ref) (fs : List (Name × Value M)) (hR : R σ τ) :
    R (M.setFields σ r fs) (M.setFields τ (F.addr r) (F.fields fs)) := by
  rw [M.laws.setFields_eq, M.laws.setFields_eq]
  exact foldl_keeps (R := R) (fun p hR => h.setField r p.1 p.2 hR) fs hR

theorem setProps {σ τ : M.Store} (r : Ref) (ps : List (Key M.toSorts × Property M.toSorts)) (hR : R σ τ) :
    R (M.setProps σ r ps) (M.setProps τ (F.addr r) (ps.map fun p => (F.key p.1, F.property p.2))) := by
  rw [M.laws.setProps_eq, M.laws.setProps_eq]
  exact foldl_keeps (R := R) (fun p hR => h.setProp r p.1 p.2 hR) ps hR

end Fills

/-! ## The exact store -/

namespace Exact

open EcmaEngine

/-- A cell with its unknowns filled in. -/
structure CellFilled (F : Filling sorts) (c d : Cell) : Prop where
  kind : d.kind = c.kind
  fields : d.fields = F.fields c.fields
  elems : d.elems.toList = c.elems.toList.map F.val
  props : d.props.toList = c.props.toList.map fun p => (F.key p.1, F.property p.2)
  bindings : d.bindings.toList = c.bindings.toList.map fun p => (p.1, F.binding p.2)
  suspended : d.suspended = c.suspended.map F.frame

/-- The same of what there is at an address. -/
inductive AtFilled (F : Filling sorts) : Option Cell → Option Cell → Prop where
  | none : AtFilled F .none .none
  | some {c d} (h : CellFilled F c d) : AtFilled F (.some c) (.some d)

/-- `τ` is the store `σ` with its unknowns filled in. New cells come at addresses that go together: both stores number them
in their order. -/
structure Filled (F : Filling sorts) (σ τ : Store) : Prop where
  next : ∀ k, F.addr (σ.size + k) = τ.size + k
  cells : ∀ r, AtFilled F (σ.cell? r) (τ.cell? (F.addr r))

variable {F : Filling sorts} {σ τ : Store}

theorem lookup_map {κ α β : Type} [Hashed κ] {g : κ → κ} {f : α → β} (hg : ∀ a b, Hashed.same (g a) (g b) = Hashed.same a b) (k : κ) :
    ∀ ps : List (κ × α), lookup Hashed.same (g k) (ps.map fun p => (g p.1, f p.2)) = (lookup Hashed.same k ps).map f
  | [] => rfl
  | (k', a) :: ps => by
    simp only [List.map_cons, lookup, hg]
    split
    · rfl
    · exact lookup_map hg k ps

theorem write_map {κ α β : Type} [Hashed κ] {g : κ → κ} {f : α → β} (hg : ∀ a b, Hashed.same (g a) (g b) = Hashed.same a b) (k : κ) (a : α) :
    ∀ ps : List (κ × α), write Hashed.same (g k) (f a) (ps.map fun p => (g p.1, f p.2)) = (write Hashed.same k a ps).map fun p => (g p.1, f p.2)
  | [] => rfl
  | (k', b) :: ps => by
    simp only [List.map_cons, write, hg]
    split
    · rfl
    · rw [write_map hg k a ps]; rfl

theorem erase_map {κ α β : Type} [Hashed κ] {g : κ → κ} {f : α → β} (hg : ∀ a b, Hashed.same (g a) (g b) = Hashed.same a b) (k : κ) :
    ∀ ps : List (κ × α), erase Hashed.same (g k) (ps.map fun p => (g p.1, f p.2)) = (erase Hashed.same k ps).map fun p => (g p.1, f p.2)
  | [] => rfl
  | (k', b) :: ps => by
    simp only [List.map_cons, erase, hg]
    split
    · exact erase_map hg k ps
    · rw [erase_map hg k ps]; rfl

theorem same_key (a b : Key sorts) : Hashed.same (F.key a) (F.key b) = Hashed.same a b := by
  rw [Bool.eq_iff_iff]
  exact (keySame_iff _ _).trans (Iff.trans ⟨F.key_inj, congrArg _⟩ (keySame_iff _ _).symm)

theorem Filled.change {f g : Cell → Cell} (h : Filled F σ τ) (r : Ref) (hf : ∀ c d, CellFilled F c d → CellFilled F (f c) (g d)) :
    Filled F (σ.change f r) (τ.change g (F.addr r)) where
  next := h.next
  cells r' := by
    rw [Store.cell?_change, Store.cell?_change]
    have hc := h.cells r'
    by_cases hr : r' = r
    · subst hr
      rw [ite_eq_left rfl, ite_eq_left rfl]
      revert hc
      generalize σ.cell? r' = c, τ.cell? (F.addr r') = d
      intro hc
      cases hc with
      | none => exact .none
      | some hc => exact .some (hf _ _ hc)
    · rw [ite_eq_right hr, ite_eq_right (fun e => hr (F.addr_inj e))]
      exact hc

theorem Filled.add {c d : Cell} (h : Filled F σ τ) (hc : CellFilled F c d) : Filled F (σ.add c).2 (τ.add d).2 where
  next k := by
    show F.addr (σ.size + 1 + k) = τ.size + 1 + k
    rw [Nat.add_assoc, h.next, Nat.add_assoc]
  cells r := by
    rw [Store.cell?_add, Store.cell?_add]
    have hs : F.addr σ.size = τ.size := h.next 0
    by_cases hr : r = σ.size
    · rw [ite_eq_left hr, ite_eq_left (by rw [hr, hs])]; exact .some hc
    · rw [ite_eq_right hr, ite_eq_right (fun e => hr (F.addr_inj (e.trans hs.symm)))]; exact h.cells r

/-- A question about a cell, where both have the same answer when there is none. -/
theorem Filled.ask {α β : Type} (h : Filled F σ τ) (r : Ref) (to : α → β) (q : Option Cell → α) (q' : Option Cell → β) (hn : q' none = to (q none))
    (hs : ∀ c d, CellFilled F c d → q' (some d) = to (q (some c))) : q' (τ.cell? (F.addr r)) = to (q (σ.cell? r)) := by
  have hc := h.cells r
  revert hc
  generalize σ.cell? r = c, τ.cell? (F.addr r) = d
  intro hc
  cases hc with
  | none => exact hn
  | some hc => exact hs _ _ hc

theorem withElems_toList (c : Cell) (r : Row (Val sorts)) : (c.withElems r).elems.toList = r.toList := rfl

namespace Filled

/-- What a question about the pairs of a cell gives. -/
theorem prop (h : Filled F σ τ) (r : Ref) (k : Key sorts) : (Store.props τ (F.addr r)).get? (F.key k) = ((Store.props σ r).get? k).map F.property := by
  have hp : (Store.props τ (F.addr r)).toList = (Store.props σ r).toList.map fun p => (F.key p.1, F.property p.2) :=
    h.ask r (List.map fun p => (F.key p.1, F.property p.2))
      (fun c => (match c with | some c => c.props | none => .empty : Pairs (Key sorts) (Property sorts)).toList)
      (fun c => (match c with | some c => c.props | none => .empty : Pairs (Key sorts) (Property sorts)).toList) rfl fun _ _ hc => hc.props
  rw [Pairs.get?_eq, Pairs.get?_eq, hp]
  exact lookup_map same_key k _

theorem props (h : Filled F σ τ) (r : Ref) : (Store.props τ (F.addr r)).toList = (Store.props σ r).toList.map fun p => (F.key p.1, F.property p.2) :=
  h.ask r (List.map fun p => (F.key p.1, F.property p.2))
    (fun c => (match c with | some c => c.props | none => .empty : Pairs (Key sorts) (Property sorts)).toList)
    (fun c => (match c with | some c => c.props | none => .empty : Pairs (Key sorts) (Property sorts)).toList) rfl fun _ _ hc => hc.props

theorem bindings (h : Filled F σ τ) (r : Ref) : (Store.bindings τ (F.addr r)).toList = (Store.bindings σ r).toList.map fun p => (p.1, F.binding p.2) :=
  h.ask r (List.map fun p => (p.1, F.binding p.2))
    (fun c => (match c with | some c => c.bindings | none => .empty : Pairs Text (Binding sorts)).toList)
    (fun c => (match c with | some c => c.bindings | none => .empty : Pairs Text (Binding sorts)).toList) rfl fun _ _ hc => hc.bindings

theorem binding (h : Filled F σ τ) (r : Ref) (n : Text) : (Store.bindings τ (F.addr r)).get? n = ((Store.bindings σ r).get? n).map F.binding := by
  rw [Pairs.get?_eq, Pairs.get?_eq, h.bindings]
  exact lookup_map (g := id) (fun _ _ => rfl) n _

theorem elems (h : Filled F σ τ) (r : Ref) : (Store.elems τ (F.addr r)).toList = (Store.elems σ r).toList.map F.val :=
  h.ask r (List.map F.val) (fun c => (match c with | some c => c.elems | none => {} : Row (Val sorts)).toList)
    (fun c => (match c with | some c => c.elems | none => {} : Row (Val sorts)).toList) rfl fun _ _ hc => hc.elems

theorem fields (h : Filled F σ τ) (r : Ref) : Store.fields τ (F.addr r) = F.fields (Store.fields σ r) :=
  h.ask r F.fields (fun c => match c with | some c => c.fields | none => []) (fun c => match c with | some c => c.fields | none => []) rfl
    fun _ _ hc => hc.fields

theorem field (h : Filled F σ τ) (r : Ref) (f : Name) : Store.field τ (F.addr r) f = F.val (Store.field σ r f) := by
  unfold Store.field
  rw [h.fields, F.find?_fields]
  cases find? f (Store.fields σ r) <;> rfl

theorem setField (h : Filled F σ τ) (r : Ref) (f : Name) (v : Val sorts) : Filled F (σ.setField r f v) (τ.setField (F.addr r) f (F.val v)) := by
  refine h.change r fun c d hc => { hc with fields := ?_ }
  show setIn f (F.val v) d.fields = F.fields (setIn f v c.fields)
  rw [hc.fields, F.fields_setIn]

/-- A change of the elements alone. -/
theorem changeElems (h : Filled F σ τ) (r : Ref) (f g : Cell → Row (Val sorts))
    (hf : ∀ c d, CellFilled F c d → (g d).toList = (f c).toList.map F.val) :
    Filled F (σ.change (fun c => c.withElems (f c)) r) (τ.change (fun c => c.withElems (g c)) (F.addr r)) :=
  h.change r fun c d hc => { kind := hc.kind, fields := hc.fields, elems := hf c d hc, props := hc.props, bindings := hc.bindings, suspended := hc.suspended }

theorem setProp (h : Filled F σ τ) (r : Ref) (k : Key sorts) (p : Property sorts) :
    Filled F (σ.setProp r k p) (τ.setProp (F.addr r) (F.key k) (F.property p)) := by
  refine h.change r fun c d hc => { hc with props := ?_ }
  show (d.props.set (F.key k) (F.property p)).toList = _
  rw [Pairs.toList_set, Pairs.toList_set, hc.props]
  exact write_map same_key k p _

theorem removeProp (h : Filled F σ τ) (r : Ref) (k : Key sorts) : Filled F (σ.removeProp r k) (τ.removeProp (F.addr r) (F.key k)) := by
  refine h.change r fun c d hc => { hc with props := ?_ }
  show (d.props.remove (F.key k)).toList = _
  rw [Pairs.toList_remove, Pairs.toList_remove, hc.props]
  exact erase_map same_key k _

theorem setBinding (h : Filled F σ τ) (r : Ref) (n : Text) (b : Binding sorts) :
    Filled F (σ.setBinding r n b) (τ.setBinding (F.addr r) n (F.binding b)) := by
  refine h.change r fun c d hc => { hc with bindings := ?_ }
  show (d.bindings.set n (F.binding b)).toList = _
  rw [Pairs.toList_set, Pairs.toList_set, hc.bindings]
  exact write_map (g := id) (fun _ _ => rfl) n b _

theorem removeBinding (h : Filled F σ τ) (r : Ref) (n : Text) : Filled F (σ.removeBinding r n) (τ.removeBinding (F.addr r) n) := by
  refine h.change r fun c d hc => { hc with bindings := ?_ }
  show (d.bindings.remove n).toList = _
  rw [Pairs.toList_remove, Pairs.toList_remove, hc.bindings]
  exact erase_map (g := id) (fun _ _ => rfl) n _

theorem setElems (h : Filled F σ τ) (r : Ref) (vs : List (Val sorts)) : Filled F (σ.setElems r vs) (τ.setElems (F.addr r) (vs.map F.val)) :=
  h.changeElems r (fun _ => .ofList vs) (fun _ => .ofList (vs.map F.val)) fun c d hc => by rw [Row.toList_ofList, Row.toList_ofList]

theorem extend (h : Filled F σ τ) (r other : Ref) (vs : List (Val sorts)) :
    Filled F (σ.extend r other vs) (τ.extend (F.addr r) (F.addr other) (vs.map F.val)) :=
  h.changeElems r (fun _ => (σ.elems other).pushAll vs) (fun _ => (τ.elems (F.addr other)).pushAll (vs.map F.val)) fun c d hc => by
    rw [Row.toList_pushAll, Row.toList_pushAll, h.elems, List.map_append]

theorem setElem (h : Filled F σ τ) (r : Ref) (i : Nat) (v : Val sorts) : Filled F (σ.setElem r i v) (τ.setElem (F.addr r) i (F.val v)) :=
  h.changeElems r (fun c => c.elems.set i v) (fun c => c.elems.set i (F.val v)) fun c d hc => by
    rw [Row.toList_set, Row.toList_set, hc.elems, List.map_set]

theorem push (h : Filled F σ τ) (r : Ref) (v : Val sorts) : Filled F (σ.push r v) (τ.push (F.addr r) (F.val v)) :=
  h.changeElems r (fun c => c.elems.push v) (fun c => c.elems.push (F.val v)) fun c d hc => by
    rw [Row.toList_push, Row.toList_push, hc.elems, List.map_append]; rfl

theorem removeFirst (h : Filled F σ τ) (r : Ref) : Filled F (σ.removeFirst r) (τ.removeFirst (F.addr r)) :=
  h.changeElems r (fun c => c.elems.removeFirst) (fun c => c.elems.removeFirst) fun c d hc => by
    rw [Row.toList_removeFirst, Row.toList_removeFirst, hc.elems, List.map_tail]

theorem alloc_ref (h : Filled F σ τ) (k : Name) (fs : List (Name × Val sorts)) : (τ.alloc k (F.fields fs)).1 = F.addr (σ.alloc k fs).1 := (h.next 0).symm

theorem alloc (h : Filled F σ τ) (k : Name) (fs : List (Name × Val sorts)) : Filled F (σ.alloc k fs).2 (τ.alloc k (F.fields fs)).2 :=
  h.add { kind := rfl, fields := (F.fields_present fs).symm, elems := rfl, props := rfl, bindings := rfl, suspended := rfl }

end Filled

/-- Answers of an implementation that go along with every filling: they depend neither on where the cells are nor on what the unknowns in them stand for. -/
class AnswersFilled (answers : Answers) : Prop where
  filled : ∀ {F : Filling sorts} {σ τ : Store} (what : Name) (args : List (Val sorts)), Filled F σ τ → (∀ v ∈ args, F.isUnknown v = false) →
    AnswerFilled F (Filled F) (answers what args σ) (answers what (args.map F.val) τ)

/-- spec 020 FR8: every operation of the exact store does with unknowns what it does with the values in their place, when the answers of the implementation go along
(`Exact.fills` in Facts.Answers). -/
theorem fills_of (p : Profile) (answers : Answers) (F : Filling sorts) (ha : AnswersFilled (withAnswers p answers).implementation) :
    Fills (withAnswers p answers) F (Filled F) where
  kind r h := h.ask r id (fun c => match c with | some c => some c.kind | none => none) (fun c => match c with | some c => some c.kind | none => none)
    rfl fun c d hc => congrArg some hc.kind
  field r f h := h.field r f
  fields r h := h.fields r
  elems r h := h.elems r
  prop r k h := h.prop r k
  propKeys {σ τ} r h := by
    show (Store.props τ (F.addr r)).toList.map Prod.fst = ((Store.props σ r).toList.map Prod.fst).map F.key
    rw [h.props, List.map_map, List.map_map]; rfl
  props r h := h.props r
  binding r n h := h.binding r n
  bindings r h := h.bindings r
  suspended r h := h.ask r (List.map F.frame) (fun c => match c with | some c => c.suspended | none => [])
    (fun c => match c with | some c => c.suspended | none => []) rfl fun c d hc => hc.suspended
  alloc_ref k fs h := h.alloc_ref k fs
  alloc k fs h := h.alloc k fs
  setField r f v h := h.setField r f v
  setElems r vs h := h.setElems r vs
  extend r other vs h := h.extend r other vs
  setElem r i v h := h.setElem r i v
  push r v h := h.push r v
  removeFirst r h := h.removeFirst r
  setProp r k p h := h.setProp r k p
  removeProp r k h := h.removeProp r k
  setBinding r n b h := h.setBinding r n b
  removeBinding r n h := h.removeBinding r n
  setSuspended r fs h := h.change r fun c d hc => { hc with suspended := rfl }
  implementation what args h hk := ha.filled what args h hk

end Exact

end Facts
