import Facts.Lists

/-!
# More primitives on objects, with unknowns

Those that make an object with the intrinsic objects of a realm or the slots that the specification names, those that give the keys of its properties, and those that look
something up in a table (spec 020 FR8).
-/

namespace Facts

open Ecma Ecma.Machine
open Ecma.Notation (Lit PropKey PropValue PropertyDef)

variable {M : Model} {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store} {E : Env M}

/-- What is there, as a result: an unknown is something, too. -/
theorem there_or_fail (hR : R σ τ) (why : Fault) (v : Value M) :
    Alike F R F.val (match v with | .absent => .fail why σ | v => .ok v σ) (match F.val v with | .absent => .fail why τ | v => .ok v τ) := by
  cases v with
  | sym r =>
    have := Alike.ok (F := F) (to := F.val) (a := (.sym r : Value M)) hR
    obtain ⟨⟨w, hw⟩, e⟩ := F.val_sym_lang r
    rw [e] at this ⊢
    cases w <;> first
      | (cases hw; done)
      | exact this
  | absent => exact .fail
  | _ => exact .ok hR

/-! ## New objects -/

theorem fields_append (fs gs : List (Name × Value M)) : F.fields (fs ++ gs) = F.fields fs ++ F.fields gs := List.map_append

/-- A new object with internal slots and internal methods, as a result. -/
def created (fs : List (Name × Value M)) (σ : M.Store) : Res M (Value M) :=
  match Prim.createObject fs σ with
  | (o, σ) => .ok (.obj o) σ

theorem created_alike (h : Fills M F R) (hR : R σ τ) (fs : List (Name × Value M)) : Alike F R F.val (created fs σ) (created (F.fields fs) τ) := by
  have := alloc_alike h (h.alloc n%"List" [] hR) n%"Object" (fs ++ [(n%"PrivateElements", .list (M.alloc σ n%"List" []).1)]) .obj fun _ => rfl
  rw [fields_append] at this
  show Alike F R F.val (.ok (.obj (M.alloc (M.alloc σ n%"List" []).2 n%"Object" _).1) _) (.ok (.obj (M.alloc (M.alloc τ n%"List" []).2 n%"Object" _).1) _)
  rw [show (M.alloc τ n%"List" []).1 = F.addr (M.alloc σ n%"List" []).1 from h.alloc_ref n%"List" [] hR]
  exact this

theorem isConstructorSteps_eq (E : Env M) (v : Value M) : Prim.isConstructorSteps (F.env E) (F.val v) = Prim.isConstructorSteps E v := by by_kind v

/-- Whether the address of a new Symbol is that of no unknown. -/
def makesSymbol : Check M := fun K _ args σ => match args with
  | [description] => K.clear (.sym (M.alloc σ n%"Symbol" [(n%"Description", description)]).1)
  | _ => true

/-! ## Keys -/

/-- Whether no key of an object is an unknown. -/
def hasClearKeys : Check M := fun K _ args σ => match args with
  | [.obj o] => K.clears (Prim.symbolKeys (M.propKeys σ o))
  | _ => true

/-- A key beside its index. -/
def Filling.indexed (F : Filling M.toSorts) (p : Nat × Value M) : Nat × Value M := (p.1, F.val p.2)

theorem insertIndex_map (n : Nat) (k : Value M) : ∀ ks : List (Nat × Value M), Prim.insertIndex n (F.val k) (ks.map F.indexed) = (Prim.insertIndex n k ks).map F.indexed
  | [] => rfl
  | (m, j) :: ks => by
    simp only [List.map_cons, Filling.indexed, Prim.insertIndex]
    split
    · rfl
    · show _ = _ :: _; rw [← insertIndex_map n k ks]; rfl

theorem indexKeys_map : ∀ (ks : List (Key M.toSorts)) (acc : List (Nat × Value M)), Prim.indexKeys (ks.map F.key) (acc.map F.indexed) = (Prim.indexKeys ks acc).map F.indexed
  | [], _ => rfl
  | .sym _ :: ks, acc => indexKeys_map ks acc
  | .str s :: ks, acc => by
    simp only [List.map_cons, Filling.key, Prim.indexKeys]
    split
    · next n _ => rw [← indexKeys_map ks, ← insertIndex_map]; rfl
    · exact indexKeys_map ks acc

theorem reverseKeys_map : ∀ (ks : List (Nat × Value M)) (acc : List (Value M)), Prim.reverseKeys (ks.map F.indexed) (acc.map F.val) = (Prim.reverseKeys ks acc).map F.val
  | [], _ => rfl
  | (_, k) :: ks, acc => reverseKeys_map ks (k :: acc)

theorem stringKeys_map : ∀ ks : List (Key M.toSorts), Prim.stringKeys (ks.map F.key) = (Prim.stringKeys ks).map F.val
  | [] => rfl
  | .sym _ :: ks => stringKeys_map ks
  | .str s :: ks => by
    simp only [List.map_cons, Filling.key, Prim.stringKeys]
    split
    · exact stringKeys_map ks
    · rw [stringKeys_map ks]; rfl

theorem symbolKeys_map (hF : F.Knows K) : ∀ {ks : List (Key M.toSorts)}, K.clears (Prim.symbolKeys ks) = true →
    Prim.symbolKeys (ks.map F.key) = (Prim.symbolKeys ks).map F.val
  | [], _ => rfl
  | .str _ :: ks, h => symbolKeys_map hF (ks := ks) h
  | .sym r :: ks, h => by
    have h := K.clears_cons h
    show Val.sym (F.addr r) :: Prim.symbolKeys (ks.map F.key) = F.val (.sym r) :: _
    rw [hF.sym (hF.clear_sym h.1), symbolKeys_map hF h.2]

/-! ## The text of a function -/

/-- Whether the name of a function is no unknown: a function with a name that is no String has a text without one. -/
def hasClearName : Check M := fun K _ args σ => match args with
  | [.obj f] => K.clear (M.field σ f n%"InitialName")
  | _ => true

theorem algorithmOf_eq (h : Fills M F R) (hR : R σ τ) (f : Ref) : Prim.algorithmOf τ (F.addr f) = Prim.algorithmOf σ f := by
  have hc : (match M.field τ (F.addr f) n%"Call" with | .alg a => some a | _ => none) = (match M.field σ f n%"Call" with | .alg a => some a | _ => none : Option Name) := by
    rw [h.field f _ hR]
    generalize M.field σ f n%"Call" = v
    by_kind v
  unfold Prim.algorithmOf
  rw [h.field f _ hR]
  generalize M.field σ f n%"Behaviour" = v
  cases v with
  | sym r =>
    obtain ⟨⟨w, hw⟩, e⟩ := F.val_sym_lang r
    rw [e]
    cases w <;> first
      | (cases hw; done)
      | exact hc
  | alg a => rfl
  | closure a vs => rfl
  | _ => exact hc

/-! ## Tables -/

/-- Whether it is known of each key in a table if it is the one that is looked for. -/
def tellsKeys : Check M := fun K E args σ => match args with
  | .enum table :: key :: more => match E.prog.tables.find? table with
    | some rows => rows.all fun row => match Prim.literal E σ row.1 with
      | .ok k => K.tells (!more.isEmpty) key k
      | .error _ => true
    | none => true
  | _ => true

theorem lookUp_alike (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (byValue : Bool) (key : Value M) : ∀ rows : List (Lit × Lit),
    (∀ row ∈ rows, ∀ k, Prim.literal E σ row.1 = .ok k → K.tells byValue key k = true) →
    Alike F R F.val (Prim.lookUp E (sameIn byValue key) σ rows) (Prim.lookUp (F.env E) (sameIn byValue (F.val key)) τ rows)
  | [], _ => .fail
  | (l, m) :: rows, ht => by
    simp only [Prim.lookUp, literal_eq h hF hR]
    cases hl : Prim.literal E σ l with
    | error why => exact .fail
    | ok k =>
      simp only [Except.map, Knowledge.tells_sound hF (ht _ (.head _) k hl)]
      cases sameIn byValue key k with
      | true =>
        cases Prim.literal E σ m with
        | error why => exact .fail
        | ok v => exact .ok hR
      | false => exact lookUp_alike h hF hR byValue key rows fun row hr => ht row (.tail _ hr)

/-! ## The global object -/

theorem numbersInTable_map : ∀ (ps : List PropertyDef) (i : Nat), (Prim.numbersInTable (M := M) i ps).map F.val = Prim.numbersInTable i ps
  | [], _ => rfl
  | p :: ps, i => by
    unfold Prim.numbersInTable
    split
    · rw [List.map_cons, numbersInTable_map ps]; rfl
    · exact numbersInTable_map ps (i + 1)

theorem keyOf_eq (h : Fills M F R) (hR : R σ τ) (k : PropKey) : Prim.keyOf (F.env E) τ k = F.val (Prim.keyOf E σ k) := by
  cases k with
  | string s => rfl
  | symbol x => exact h.field _ x hR

/-- What is there, as an option. -/
theorem some_there (v : Value M) : (match F.val v with | .absent => none | v => some v) = (match v with | .absent => none | v => some v).map F.val := by
  cases v with
  | sym r => show _ = some (F.val (.sym r)); by_unknown
  | _ => rfl

theorem fieldOfField_eq (h : Fills M F R) (hR : R σ τ) (r : Ref) (f g : Name) :
    (match M.field τ (F.addr r) f with | .record s => (match M.field τ s g with | .absent => none | v => some v) | _ => none) =
      (match M.field σ r f with | .record s => (match M.field σ s g with | .absent => none | v => some v) | _ => none : Option (Value M)).map F.val := by
  rw [h.field r f hR]
  generalize M.field σ r f = v
  cases v with
  | record s => simp only [Filling.val, h.field s g hR]; exact some_there _
  | sym r => by_unknown
  | _ => rfl

theorem globalValue_eq (h : Fills M F R) (hR : R σ τ) (realm : Ref) (v : PropValue) :
    Prim.globalValue (F.addr realm) τ v = (Prim.globalValue realm σ v).map F.val := by
  cases v with
  | lit l => cases l with
    | intrinsic x => exact fieldOfField_eq h hR realm n%"Intrinsics" x
    | number n => cases n with
      | infinity b => cases b <;> rfl
      | _ => rfl
    | _ => rfl
  | globalThis => exact fieldOfField_eq h hR realm n%"GlobalEnv" n%"GlobalThisValue"
  | _ => rfl

namespace Prims

theorem newError : Carries (M := M) Prim.newError := by
  intro F K R h hF E σ τ hR args hc
  unfold Prim.newError
  split
  · next ctor =>
    simp only [List.map_cons, List.map_nil, Filling.val, intrinsic_eq h hF hR]
    cases Prim.intrinsic E (ctor * 2 ^ 80 + n%".prototype") σ with
    | none => exact .fail
    | some proto => exact created_alike h hR [(n%"Prototype", proto), (n%"Extensible", .bool true), (n%"ErrorData", .undefined)]
  · exact .fail

theorem newWrapper : Carries (M := M) Prim.newWrapper := by
  intro F K R h hF E σ τ hR args hc
  unfold Prim.newWrapper
  split
  · next ctor slot v =>
    simp only [List.map_cons, List.map_nil, Filling.val, intrinsic_eq h hF hR]
    cases Prim.intrinsic E (ctor * 2 ^ 80 + n%".prototype") σ with
    | none => exact .fail
    | some proto => exact created_alike h hR [(n%"Prototype", proto), (n%"Extensible", .bool true), (slot, v)]
  · exact .fail

theorem newBuiltinFunction : Follows (M := M) Prim.newBuiltinFunction := by
  intro F R h E σ τ hR args hk
  unfold Prim.newBuiltinFunction
  split
  · next behaviour r =>
    simp only [List.map_cons, List.map_nil, Filling.val, h.elems r hR, slots_eq, isConstructorSteps_eq]
    cases Prim.slots (M.elems σ r) with
    | none => exact .fail
    | some fs =>
      simp only [Option.map_some]
      have hm := methodOf_val (F := F) E n%"built-in function object"
      cases Prim.isConstructorSteps E behaviour with
      | true =>
        have := created_alike h hR (fs ++ (n%"Behaviour", behaviour) :: [(n%"Call", Prim.methodOf E n%"built-in function object" n%"Call"),
          (n%"Construct", Prim.methodOf E n%"built-in function object" n%"Construct")])
        rw [fields_append] at this
        simp only [Filling.fields, List.map_cons, List.map_nil, hm] at this
        exact this
      | false =>
        have := created_alike h hR (fs ++ (n%"Behaviour", behaviour) :: [(n%"Call", Prim.methodOf E n%"built-in function object" n%"Call")])
        rw [fields_append] at this
        simp only [Filling.fields, List.map_cons, List.map_nil, hm] at this
        exact this
  · exact .fail

theorem newSymbol : CarriesIf (M := M) makesSymbol Prim.newSymbol := by
  intro F K R h hF E σ τ hR args hc hs
  unfold Prim.newSymbol
  split
  · next description =>
    have hr := h.alloc_ref n%"Symbol" [(n%"Description", description)] hR
    have hn : F.val (.sym (M.alloc σ n%"Symbol" [(n%"Description", description)]).1) = .sym (F.addr (M.alloc σ n%"Symbol" [(n%"Description", description)]).1) :=
      hF.sym (hF.clear_sym hs)
    rw [← hr] at hn
    show Alike F R F.val (.ok (.sym (M.alloc σ n%"Symbol" _).1) _) (.ok (.sym (M.alloc τ n%"Symbol" (F.fields [(n%"Description", description)])).1) _)
    rw [← hn]
    exact .ok (h.alloc n%"Symbol" _ hR)
  · exact .fail

theorem ownArrayIndexKeys : Follows (M := M) Prim.ownArrayIndexKeys := by
  intro F R h E σ τ hR args hk
  unfold Prim.ownArrayIndexKeys
  split
  · next o =>
    have hi := indexKeys_map (F := F) (M.propKeys σ o) []
    have hr := reverseKeys_map (F := F) (Prim.indexKeys (M.propKeys σ o) []) []
    simp only [List.map_nil] at hi hr
    simp only [List.map_cons, List.map_nil, Filling.val, h.propKeys o hR, hi, hr]
    exact newList_alike h hR _
  · exact .fail

theorem ownStringKeys : Follows (M := M) Prim.ownStringKeys := by
  intro F R h E σ τ hR args hk
  unfold Prim.ownStringKeys
  split
  · next o =>
    simp only [List.map_cons, List.map_nil, Filling.val, h.propKeys o hR, stringKeys_map]
    exact newList_alike h hR _
  · exact .fail

theorem ownSymbolKeys : CarriesIf (M := M) hasClearKeys Prim.ownSymbolKeys := by
  intro F K R h hF E σ τ hR args hc hs
  unfold Prim.ownSymbolKeys
  split
  · next o =>
    simp only [List.map_cons, List.map_nil, Filling.val, h.propKeys o hR, symbolKeys_map hF hs]
    exact newList_alike h hR _
  · exact .fail

theorem intrinsicNamed : Follows (M := M) Prim.intrinsicNamed := by
  intro F R h E σ τ hR args hk
  unfold Prim.intrinsicNamed
  split
  · next realm s =>
    simp only [List.map_cons, List.map_nil, Filling.val, h.field realm _ hR]
    generalize M.field σ realm n%"Intrinsics" = v
    cases v with
    | record is => simp only [Filling.val, h.field is _ hR]; exact there_or_fail hR _ _
    | _ => exact .fail
  · exact .fail

theorem slotsOf : Follows (M := M) Prim.slotsOf := by
  intro F R h E σ τ hR args hk
  unfold Prim.slotsOf
  split
  · simp only [List.map_cons, List.map_nil, Filling.val, Filling.env_prog]
    split
    · exact newList_alike' h hR (by rw [List.map_map]; rfl)
    · exact .fail
  · exact .fail

theorem globalProperties : Follows (M := M) Prim.globalProperties := by
  intro F R h E σ τ hR args hk
  unfold Prim.globalProperties
  split
  · exact newList_alike' h hR (numbersInTable_map ..)
  · exact .fail

theorem propertyName : Follows (M := M) Prim.propertyName := by
  intro F R h E σ τ hR args hk
  unfold Prim.propertyName
  split
  · simp only [List.map_cons, List.map_nil, Filling.val, keyOf_eq h hR, Filling.env_prog]
    split
    · exact .ok hR
    · exact .fail
  · exact .fail

theorem propertyDescriptor : Follows (M := M) Prim.propertyDescriptor := by
  intro F R h E σ τ hR args hk
  unfold Prim.propertyDescriptor
  split
  · next i realm =>
    simp only [List.map_cons, List.map_nil, Filling.val, globalValue_eq h hR, Filling.env_prog]
    split
    · next k v w e c _ =>
      cases Prim.globalValue realm σ v with
      | none => exact .fail
      | some v => exact alloc_alike h hR _ [(n%"Value", v), (n%"Writable", .bool w), (n%"Enumerable", .bool e), (n%"Configurable", .bool c)] .record fun _ => rfl
    · exact .fail
  · exact .fail

theorem nativeFunctionSource : CarriesIf (M := M) hasClearName Prim.nativeFunctionSource := by
  intro F K R h hF E σ τ hR args hc hs
  unfold Prim.nativeFunctionSource
  split
  · next f =>
    simp only [hasClearName] at hs
    simp only [List.map_cons, List.map_nil, Filling.val, algorithmOf_eq h hR, h.field f _ hR]
    revert hs
    generalize M.field σ f n%"InitialName" = v
    intro hs
    cases Prim.algorithmOf σ f with
    | none => exact .fail
    | some a =>
      cases v with
      | str s =>
        cases M.hasNativeSyntax with
        | false => exact newString_alike hR _
        | true =>
          simp only [Filling.val, show Prim.isNativeName (F.env E) (M.strUnits s) = Prim.isNativeName E (M.strUnits s) from rfl]
          split
          · exact newString_alike hR _
          · exact newString_alike hR _
          · exact .fail
      | sym r => rw [hF.sym (hF.clear_sym hs)]; exact newString_alike hR _
      | _ => exact newString_alike hR _
  · exact .fail

theorem tableValue : CarriesIf (M := M) tellsKeys Prim.tableValue := by
  intro F K R h hF E σ τ hR args hc hs
  unfold Prim.tableValue
  split
  · next table key more =>
    simp only [List.map_cons, Filling.val, List.isEmpty_map, Filling.env_prog]
    split
    · next rows ht =>
      refine lookUp_alike h hF hR _ key rows fun row hr k hk => ?_
      simp only [tellsKeys, ht] at hs
      have := List.all_eq_true.1 hs row hr
      rw [hk] at this
      exact this
    · exact .fail
  · exact .fail

end Prims

end Facts
