import Facts.Operation
import Facts.Steps

/-!
# What the steps return when they compare

IsLessThan (§7.2.12) of two Strings, and ToBoolean (§7.1.2) of a Number or a String, for all of them, in every model, with every host, and for every program that has these steps of
ES2026 (spec 025 FR5). lean-web says what IsLessThan returns for two Numbers.
-/

namespace Facts

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest EcmaEngine.ShortcutCorrect
open EcmaEngine.ShortcutCorrect.Dates (test_is test_compare test_and eval_var evalArgs_one evalArgs_two eval_prim eval_sub args_var)
open EcmaEngine.ShortcutCorrect.Numbers (HasNumbers)
open EcmaEngine.ShortcutCorrect.Properties (test_isA)

variable {M : Model} {H : HostOps M} {P : Machine.Program} {σ : M.Store} {cx : List Ref} {ag : Ref}

/-! ## Strings -/

section
variable (has : HasNumbers P)
include has

/-- ToPrimitive (§7.1.1) of a String is the String. -/
theorem primitive_string (s : M.Str) : EndsIn P H cx ag σ n%"ToPrimitive" [.str s, .enum n%"number"] fun v σ' => v = .normal (.str s) ∧ σ' = σ := by
  have at_ := has.keys.fetch (a := n%"ToPrimitive") (by decide)
  exact ⟨_, has.keys.steps n%"ToPrimitive" (by decide), rfl, rfl, .no (at_ 0) (fun E _ => rfl) (.ret (at_ 22) (fun E _ => rfl) ⟨rfl, rfl⟩)⟩

/-- The loop of IsLessThan over the code units: those before the index `a` are the same. -/
theorem less_loop {s t : M.Str} {b : Bool} : ∀ (k a : Nat) {L : Locals M}, L.size = 13 → local? L 3 = .str s → local? L 4 = .str t →
    local? L 5 = Prim.nat (M.strUnits s).length → local? L 6 = Prim.nat (M.strUnits t).length → local? L 12 = .interval a k false →
    a + k = min (M.strUnits s).length (M.strUnits t).length → unitsLess ((M.strUnits s).drop a) ((M.strUnits t).drop a) = b →
      Ends P H cx ag anywhere σ n%"IsLessThan" 14 L fun v σ' => v = .normal (.bool b) ∧ σ' = σ
  | 0, a, L, hs, h3, h4, h5, h6, h12, hk, hb => by
    have at_ := has.fetch (a := n%"IsLessThan") (by decide)
    refine .past (at_ 14) (by rw [h12]; rfl) ?_
    have less : decide (((M.strUnits s).length : Int) < (M.strUnits t).length) = b := by
      rw [← hb]
      by_cases hl : (M.strUnits s).length < (M.strUnits t).length
      · obtain ⟨v, vs, e⟩ : ∃ v vs, (M.strUnits t).drop a = v :: vs := List.exists_cons_of_ne_nil fun e => by rw [List.drop_eq_nil_iff] at e; omega
        rw [e, List.drop_eq_nil_iff.2 (show (M.strUnits s).length ≤ a by omega), decide_eq_true (by omega)]; rfl
      · rw [List.drop_eq_nil_iff.2 (show (M.strUnits t).length ≤ a by omega), decide_eq_false (by omega)]
        cases (M.strUnits s).drop a <;> rfl
    refine .branch (at_ 22) (b := b) (fun E _ => (test_compare .lt (eval_var h5 nofun) (eval_var h6 nofun)).trans (congrArg (Res.ok · σ) less)) (fun h => .ret (at_ 23) (fun E _ => rfl) ⟨by rw [h], rfl⟩)
      fun h => .ret (at_ 24) (fun E _ => rfl) ⟨by rw [h], rfl⟩
  | k + 1, a, L, hs, h3, h4, h5, h6, h12, hk, hb => by
    have at_ := has.fetch (a := n%"IsLessThan") (by decide)
    obtain ⟨u, us, eu⟩ : ∃ u us, (M.strUnits s).drop a = u :: us := List.exists_cons_of_ne_nil fun e => by rw [List.drop_eq_nil_iff] at e; omega
    obtain ⟨v, vs, ev⟩ : ∃ v vs, (M.strUnits t).drop a = v :: vs := List.exists_cons_of_ne_nil fun e => by rw [List.drop_eq_nil_iff] at e; omega
    have unit {E : Env M} {L : Locals M} {x : Nat} {r : M.Str} {w : Nat} {ws : List Nat} (hx : local? L x = .str r) (h7 : local? L 7 = Prim.nat a) (e : (M.strUnits r).drop a = w :: ws) :
        eval E L (.prim .numericValue [.prim .codeUnitAt [.var x, .var 7]]) σ = .ok (Prim.nat w) σ := by
      have h : eval E L (.prim .codeUnitAt [.var x, .var 7]) σ = .ok (Prim.nat w) σ := by
        rw [eval_prim (evalArgs_two (eval_var hx nofun) (eval_var h7 nofun))]
        show (match M.strUnit r a with | some u => Prim.pure (Prim.nat u) σ | none => _) = _
        rw [M.laws.strUnit_eq, show (M.strUnits r)[a]? = some w by rw [← List.head?_drop, e]; rfl]; rfl
      rw [eval_prim (evalArgs_one h rfl)]; rfl
    have next {ws : List Nat} {w : Nat} {r : M.Str} (e : (M.strUnits r).drop a = w :: ws) : (M.strUnits r).drop (a + 1) = ws := by rw [← List.drop_drop, e]; rfl
    refine .next (at_ 14) (v := Prim.nat a) (w := .interval (a + 1) k false) (by rw [h12]; rfl) ?_
    refine .eval (at_ 15) (v := Prim.nat u) (fun E _ => unit (by locals) (by locals) eu) (.eval (at_ 16) (v := Prim.nat v) (fun E _ => unit (by locals) (by locals) ev) ?_)
    rw [eu, ev] at hb
    unfold unitsLess at hb
    have lt (x y : Nat) : decide ((x : Int) < y) = Nat.blt x y := by rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.blt_eq]; omega
    refine .branch (at_ 17) (b := Nat.blt u v) (fun E _ => (test_compare .lt (a := u) (b := v) (by the_local) (by the_local)).trans (congrArg (Res.ok · σ) (lt u v)))
      (fun h => .ret (at_ 18) (fun E _ => rfl) ⟨by rw [← hb, h], rfl⟩) fun h => ?_
    refine .branch (at_ 19) (b := Nat.blt v u) (fun E _ => (test_compare .gt (a := u) (b := v) (by the_local) (by the_local)).trans (congrArg (Res.ok · σ) (lt v u)))
      (fun h' => .ret (at_ 20) (fun E _ => rfl) ⟨by rw [← hb, h, h'], rfl⟩) fun h' => ?_
    rw [h, h'] at hb
    exact .loop (at_ 21) (less_loop k (a + 1) (by simp only [size_setLocal, hs]) (by locals) (by locals) (by locals) (by locals) (by locals) (by omega) (by rw [next eu, next ev]; exact hb))

/-- IsLessThan (§7.2.12) of two Strings. -/
theorem strings_less (s t : M.Str) (leftFirst : Bool) : EndsIn P H cx ag σ n%"IsLessThan" [.str s, .str t, .bool leftFirst] fun v σ' =>
    v = .normal (.bool (unitsLess (M.strUnits s) (M.strUnits t))) ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"IsLessThan") (by decide)
  have last {L : Locals M} (hs : L.size = 13) (h3 : local? L 3 = .str s) (h4 : local? L 4 = .str t) :
      Ends P H cx ag anywhere σ n%"IsLessThan" 10 L fun v σ' => v = .normal (.bool (unitsLess (M.strUnits s) (M.strUnits t))) ∧ σ' = σ := by
    have length {E : Env M} {L : Locals M} {x : Nat} {r : M.Str} (hx : local? L x = .str r) : eval E L (.prim .stringLength [.var x]) σ = .ok (Prim.nat (M.strUnits r).length) σ := by
      rw [eval_prim (evalArgs_one (eval_var hx nofun) rfl), ← M.laws.strLength_eq]; rfl
    refine .yes (at_ 10) (fun E _ => test_and (b := true) (b' := true) (σ₁ := σ) (σ₂ := σ) (test_isA (eval_var h3 nofun) rfl) (fun _ => test_isA (eval_var h4 nofun) rfl) nofun) ?_
    refine .eval (at_ 11) (fun E _ => length h3) (.eval (at_ 12) (fun E _ => length (by locals)) ?_)
    refine .eval (at_ 13) (v := .interval 0 (min (M.strUnits s).length (M.strUnits t).length) false) (σ' := σ) (fun E _ => ?_)
      (less_loop has _ 0 (by simp only [size_setLocal, hs]) (by locals) (by locals) (by locals) (by locals) (by locals) (by omega) rfl)
    generalize hx : (M.strUnits s).length = lx, hy : (M.strUnits t).length = ly
    have fewest : eval E (setLocal (setLocal L 5 (Prim.nat lx)) 6 (Prim.nat ly)) (.prim .min [.var 5, .var 6]) σ = .ok (Prim.nat (min lx ly)) σ := by
      rw [eval_prim (evalArgs_two (v := Prim.nat lx) (w := Prim.nat ly) (eval_var ((local?_apart _ (by decide)).trans (local?_same _ (by rw [hs]; decide))) nofun)
        (eval_var (local?_same _ (by rw [size_setLocal, hs]; decide)) nofun))]
      show Prim.defined (some (if Math.lt (.int ly) (.int lx) then .int ly else .int lx)) σ = Res.ok (Prim.nat (min lx ly)) σ
      rw [show Math.lt (.int ly) (.int lx) = decide ((ly : Int) < lx) from Math.intLt_eq ly lx]
      by_cases h : ly < lx
      · rw [decide_eq_true (by omega), show min lx ly = ly by omega]; rfl
      · rw [decide_eq_false (by omega), show min lx ly = lx by omega]; rfl
    show elementsOf (eval E _ (.prim .integersFromTo [.lit (.math 0 1), .prim .sub [.prim .min [.var 5, .var 6], .lit (.math 1 1)]]) σ) = _
    rw [eval_prim (evalArgs_two (v := Dates.int 0) (w := Dates.int ((min lx ly : Nat) - 1)) rfl (eval_sub fewest rfl))]
    show Res.ok (Val.interval 0 (((min lx ly : Nat) : Int) - 1 - 0 + 1).toNat false) σ = _
    rw [show (((min lx ly : Nat) : Int) - 1 - 0 + 1).toNat = min lx ly by omega]
  refine ⟨_, has.steps n%"IsLessThan" (by decide), rfl, rfl, ?_⟩
  cases leftFirst with
  | true =>
    refine .yes (at_ 0) (fun E _ => rfl) (.gives (at_ 1) (vs := [.str s, .enum n%"number"]) (fun E _ => rfl) (primitive_string has s) fun v σ₁ ⟨e, k⟩ => ?_)
    subst e; subst k
    refine .unwrap (at_ 2) rfl (.gives (at_ 3) (vs := [.str t, .enum n%"number"]) (fun E _ => rfl) (primitive_string has t) fun v σ₂ ⟨e, k⟩ => ?_)
    subst e; subst k
    exact .unwrap (at_ 4) rfl (.jump (at_ 5) (last rfl rfl rfl))
  | false =>
    refine .no (at_ 0) (fun E _ => rfl) (.gives (at_ 6) (vs := [.str t, .enum n%"number"]) (fun E _ => rfl) (primitive_string has t) fun v σ₁ ⟨e, k⟩ => ?_)
    subst e; subst k
    refine .unwrap (at_ 7) rfl (.gives (at_ 8) (vs := [.str s, .enum n%"number"]) (fun E _ => rfl) (primitive_string has s) fun v σ₂ ⟨e, k⟩ => ?_)
    subst e; subst k
    exact .unwrap (at_ 9) rfl (last rfl rfl rfl)

end

/-! ## Whether a value is true -/

section
variable (has : HasSteps P)
include has

/-- ToBoolean (§7.1.2) of a value that is no Boolean and no object: whether it is none of those that are false. -/
theorem truth_steps {v : Value M} {b : Bool} (hv : v ≠ .absent) (hb : ∀ E : Env M, isA E σ .boolean v = false) (ho : ∀ E : Env M, isA E σ .object v = false)
    (h : isAmong v [.undefined, .null, .num (M.numOf (.int 0)), .num M.numNegZero, .num M.numNaN, .big (M.bigOf 0), .str (M.strLit u%"")] = !b) :
    EndsIn P H cx ag σ n%"ToBoolean" [v] fun w σ' => w = .bool b ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"ToBoolean") (by decide)
  have h0 : local? (initialLocals [v] 1) 0 = v := rfl
  refine ⟨_, has.others n%"ToBoolean" (by decide), rfl, rfl, .no (at_ 0) (fun E _ => test_isA (eval_var h0 hv) (hb E)) (.branch (at_ 2) (b := !b) (fun E _ => ?_)
    (fun h => .ret (at_ 3) (fun E _ => rfl) ⟨by rw [Bool.not_eq_true'] at h; rw [h], rfl⟩) fun h => ?_)⟩
  · show aboutAll firstIsAmong (andThen (evalAll E (initialLocals [v] 1) _) (eval E (initialLocals [v] 1) (.var 0) σ)) = _
    rw [eval_var h0 hv, ← h]; rfl
  · rw [Bool.not_eq_false'] at h
    subst h
    refine .branch (at_ 4) (b := M.annexB) (fun E _ => rfl) (fun _ => .no (at_ 5) (fun E _ => ?_) (.ret (at_ 7) (fun E _ => rfl) ⟨rfl, rfl⟩)) fun _ => .ret (at_ 7) (fun E _ => rfl) ⟨rfl, rfl⟩
    exact test_and (b := false) (b' := false) (σ₁ := σ) (σ₂ := σ) (test_isA (eval_var h0 hv) (ho E)) nofun fun _ => rfl

theorem truth_of_number (x : M.Number) : EndsIn P H cx ag σ n%"ToBoolean" [.num x] fun w σ' => w = .bool (!(isZero x || M.numIs x M.numNaN)) ∧ σ' = σ := by
  refine truth_steps has nofun (fun _ => rfl) (fun _ => rfl) ?_
  rw [Bool.not_not]
  show (match M.numIs x (M.numOf (.int 0)) with | true => true | false => match M.numIs x M.numNegZero with | true => true | false => match M.numIs x M.numNaN with | true => true | false => false) = _
  unfold isZero
  cases M.numIs x (M.numOf (.int 0)) <;> cases M.numIs x M.numNegZero <;> cases M.numIs x M.numNaN <;> rfl

theorem truth_of_string (s : M.Str) : EndsIn P H cx ag σ n%"ToBoolean" [.str s] fun w σ' => w = .bool (!(M.strUnits s).isEmpty) ∧ σ' = σ := by
  refine truth_steps has nofun (fun _ => rfl) (fun _ => rfl) ?_
  rw [Bool.not_not]
  show (match M.strIs s (M.strLit u%"") with | true => true | false => false) = _
  have : M.strIs s (M.strLit u%"") = (M.strUnits s).isEmpty := by
    rw [Bool.eq_iff_iff, M.laws.strIs_iff, M.laws.strUnits_lit, List.isEmpty_iff]; exact Iff.rfl
  rw [this]
  cases (M.strUnits s).isEmpty <;> rfl

end

end Facts
