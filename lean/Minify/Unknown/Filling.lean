import Ecma.Machine.Config
import Ecma.Machine.Step

/-!
# Unknowns, and filling them in

A run of lean-web's machine in which some values are not known: what the browser gives, or what a choice decides. Such
a value is an *unknown*: a stand-in among the values of the machine itself, so that lean-web's own functions compute with
it as long as they only pass it on. A `Filling` says what each unknown is, and where the cells of the store really are.
What the machine does with the unknowns is what it does with the values that a filling puts in their place, for every
filling: that is what the modules beside this one prove, for each instruction and each primitive.
-/

namespace Minify

open Ecma Ecma.Machine

/-- The address from which on a Symbol is an unknown. No store has so many cells. -/
def firstUnknown : Nat := 2 ^ 60

/-- Whether the Symbol with this address is an unknown. -/
def isUnknownRef (r : Ref) : Bool := Nat.ble firstUnknown r

section
variable {S : Sorts}

/-- The unknown with a number. -/
def unknown (x : Nat) : Val S := .sym (firstUnknown + x)

/-- Whether a value is an unknown. -/
def isUnknown : Val S → Bool
  | .sym r => isUnknownRef r
  | _ => false

theorem isUnknown_unknown (x : Nat) : isUnknown (unknown x : Val S) = true := by
  show Nat.ble firstUnknown (firstUnknown + x) = true
  rw [Nat.ble_eq]
  exact Nat.le_add_right ..

/-- What the unknowns are, and where the cells are. An unknown is a value of the language: that is all that a program can
get from outside, and what a property or a variable can have. -/
structure Filling (S : Sorts) where
  addr : Ref → Ref
  addr_inj : ∀ {a b}, addr a = addr b → a = b
  value : Nat → LanguageValue S

namespace Filling

variable (F : Filling S)

mutual
/-- A value with its unknowns filled in. -/
def val : Val S → Val S
  | .undefined => .undefined
  | .null => .null
  | .bool b => .bool b
  | .str s => .str s
  | .sym r => match isUnknownRef r with
    | true => (F.value (r - firstUnknown)).val
    | false => .sym (F.addr r)
  | .num n => .num n
  | .big n => .big n
  | .obj r => .obj (F.addr r)
  | .math x => .math x
  | .enum e => .enum e
  | .list r => .list (F.addr r)
  | .record r => .record (F.addr r)
  | .completion t v w => .completion t (val v) (val w)
  | .closure a vs => .closure a (vals vs)
  | .alg a => .alg a
  | .node t n => .node (F.addr t) n
  | .text s => .text s
  | .real x => .real x
  | .charSet A => .charSet A
  | .interval a n d => .interval a n d
  | .prop o k => .prop (F.addr o) (val k)
  | .rest vs => .rest (vals vs)
  | .absent => .absent
/-- The same for each of some values. -/
def vals : List (Val S) → List (Val S)
  | [] => []
  | v :: vs => val v :: vals vs
end

theorem vals_eq : ∀ vs : List (Val S), F.vals vs = vs.map F.val
  | [] => rfl
  | v :: vs => by rw [vals, vals_eq vs, List.map_cons]

theorem val_unknown (x : Nat) : F.val (unknown x) = (F.value x).val := by
  have h : isUnknownRef (firstUnknown + x) = true := isUnknown_unknown (S := S) x
  show F.val (.sym (firstUnknown + x)) = _
  rw [val, h]
  simp only [Nat.add_sub_cancel_left]

theorem val_sym {r : Ref} (h : isUnknownRef r = false) : F.val (.sym r) = .sym (F.addr r) := by rw [val, h]

theorem val_sym_unknown {r : Ref} (h : isUnknownRef r = true) : F.val (.sym r) = (F.value (r - firstUnknown)).val := by rw [val, h]

theorem val_of_unknown {v : Val S} (h : isUnknown v = true) : ∃ w : LanguageValue S, F.val v = w.val := by
  cases v <;> first
    | (cases h; done)
    | exact ⟨_, F.val_sym_unknown h⟩

/-- A value of the language stays one. -/
theorem isLanguageValue_val (v : Val S) (h : v.isLanguageValue = true) : (F.val v).isLanguageValue = true := by
  cases v <;> first
    | (cases h; done)
    | rfl
    | (rw [val]; split
       · exact LanguageValue.isLanguageValue _
       · rfl)

/-- What is no value of the language is none either with its unknowns filled in. -/
theorem isLanguageValue_eq (v : Val S) : (F.val v).isLanguageValue = v.isLanguageValue := by
  cases h : v.isLanguageValue with
  | true => exact F.isLanguageValue_val v h
  | false => cases v <;> first | (cases h; done) | rfl

def lang (v : LanguageValue S) : LanguageValue S := ⟨F.val v.val, F.isLanguageValue_val _ v.isLanguageValue⟩

def key : Key S → Key S
  | .str s => .str s
  | .sym r => .sym (F.addr r)

def property : Property S → Property S
  | .data v w e c => .data (F.lang v) w e c
  | .accessor g s e c => .accessor (F.lang g) (F.lang s) e c

def binding : Binding S → Binding S
  | .direct v m s d => .direct (F.lang v) m s d
  | .uninitialized m s d => .uninitialized m s d
  | .indirect m n => .indirect (F.val m) n

def locals (L : Array (Val S)) : Array (Val S) := ⟨L.toList.map F.val⟩

def frame : Frame S → Frame S
  | .alg id pc L d => .alg id pc (F.locals L) d
  | .resumed c d => .resumed (F.addr c) d

def fields (fs : List (Name × Val S)) : List (Name × Val S) := fs.map fun p => (p.1, F.val p.2)

/-! ## What stays as it is -/

theorem key_inj {a b : Key S} (h : F.key a = F.key b) : a = b := by
  cases a <;> cases b <;> simp only [key, Key.str.injEq, Key.sym.injEq, reduceCtorEq] at h
  · rw [h]
  · rw [F.addr_inj h]

theorem beq_addr (a b : Ref) : Nat.beq (F.addr a) (F.addr b) = Nat.beq a b := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, Nat.beq_eq]
  exact ⟨F.addr_inj, congrArg _⟩

theorem val_absent_iff (v : Val S) : F.val v = .absent ↔ v = .absent := by
  constructor
  · intro h
    cases v <;> first
      | rfl
      | (simp only [val] at h; cases h; done)
      | (rename_i r
         cases hr : isUnknownRef r with
         | true =>
           have := (F.value (r - firstUnknown)).isLanguageValue
           rw [F.val_sym_unknown hr] at h; rw [h] at this; cases this
         | false => rw [F.val_sym hr] at h; cases h)
  · rintro rfl; rfl

theorem isAbsent_val (v : Val S) : (F.val v).isAbsent = v.isAbsent := by
  cases hv : v.isAbsent with
  | true =>
    have : v = .absent := by cases v <;> first | rfl | cases hv
    rw [this]; rfl
  | false =>
    cases h : (F.val v).isAbsent with
    | false => rfl
    | true =>
      have : F.val v = .absent := by revert h; cases F.val v <;> first | exact fun _ => rfl | exact fun h => by cases h
      rw [(F.val_absent_iff v).1 this] at hv; cases hv

theorem find?_fields (f : Name) : ∀ fs : List (Name × Val S), find? f (F.fields fs) = (find? f fs).map F.val
  | [] => rfl
  | (g, v) :: fs => by
    show find? f ((g, F.val v) :: F.fields fs) = _
    unfold find?
    split
    · rfl
    · exact find?_fields f fs

theorem fields_present : ∀ fs : List (Name × Val S), F.fields (present fs) = present (F.fields fs)
  | [] => rfl
  | (f, v) :: fs => by
    show F.fields (present ((f, v) :: fs)) = present ((f, F.val v) :: F.fields fs)
    unfold present
    rw [F.isAbsent_val]
    split
    · exact fields_present fs
    · show (f, F.val v) :: F.fields (present fs) = _; rw [fields_present fs]

theorem fields_without (f : Name) : ∀ fs : List (Name × Val S), F.fields (without f fs) = without f (F.fields fs)
  | [] => rfl
  | (g, v) :: fs => by
    show F.fields (without f ((g, v) :: fs)) = without f ((g, F.val v) :: F.fields fs)
    unfold without
    split
    · exact fields_without f fs
    · show (g, F.val v) :: F.fields (without f fs) = _; rw [fields_without f fs]

theorem fields_withField (f : Name) (v : Val S) : ∀ fs : List (Name × Val S),
    F.fields (withField f v fs) = withField f (F.val v) (F.fields fs)
  | [] => rfl
  | (g, w) :: fs => by
    show F.fields (withField f v ((g, w) :: fs)) = withField f (F.val v) ((g, F.val w) :: F.fields fs)
    unfold withField
    split
    · rfl
    · show (g, F.val w) :: F.fields (withField f v fs) = _; rw [fields_withField f v fs]

theorem fields_setIn (f : Name) (v : Val S) (fs : List (Name × Val S)) :
    F.fields (setIn f v fs) = setIn f (F.val v) (F.fields fs) := by
  unfold setIn
  rw [F.isAbsent_val]
  split
  · exact F.fields_without f fs
  · exact F.fields_withField f v fs

/-! ## Locals -/

theorem nth_map {α β : Type} (f : α → β) (d : α) : ∀ (l : List α) (i : Nat), nth (f d) (l.map f) i = f (nth d l i)
  | [], _ => rfl
  | a :: l, i => by cases i with
    | zero => rfl
    | succ i => exact nth_map f d l i

theorem setNth_map {α β : Type} (f : α → β) (a : α) : ∀ (l : List α) (i : Nat), setNth (f a) (l.map f) i = (setNth a l i).map f
  | [], _ => rfl
  | b :: l, i => by cases i with
    | zero => rfl
    | succ i => show f b :: setNth (f a) (l.map f) i = _; rw [setNth_map f a l i]; rfl

theorem local?_locals (L : Array (Val S)) (i : Nat) : local? (F.locals L) i = F.val (local? L i) :=
  nth_map F.val .absent L.toList i

theorem setLocal_locals (L : Array (Val S)) (i : Nat) (v : Val S) : setLocal (F.locals L) i (F.val v) = F.locals (setLocal L i v) :=
  congrArg Array.mk (setNth_map F.val v L.toList i)

end Filling

end

end Minify
