import EcmaEngine.KeyCorrect
import Facts.Operation
import Facts.Steps

/-!
# What the steps return when they calculate

The operations of §6.1.6.1 on Numbers ask whether one is *NaN*, an infinity or a zero before they calculate, and those on 32 bits make integers of them first (§7.1.6, §7.1.7). Here is
what each returns, for all Numbers, in every model, with every host, and for every program that has these steps of ES2026 (spec 025 FR5). Of a product and a quotient this is what
the model says, whose laws are those of IEEE 754-2019.
-/

namespace Facts

open Ecma Ecma.Machine EcmaEngine EcmaEngine.KernelTest EcmaEngine.ShortcutCorrect
open EcmaEngine.ShortcutCorrect.Dates (test_is test_compare test_or test_and test_not eval_var evalArgs_one evalArgs_two eval_prim eval_sub eval_modulo eval_pow evalAll_two)
open EcmaEngine.ShortcutCorrect.Numbers

variable {M : Model} {H : HostOps M} {P : Machine.Program} {σ : M.Store} {cx : List Ref} {ag : Ref}

/-! ## What is asked of a Number -/

/-- "_x_ > *+0*𝔽" -/
def isAbove : NumberView → Bool
  | .posInf => true
  | .real q => decide (0 < q)
  | _ => false

/-- "_x_ < *-0*𝔽" -/
def isBelow : NumberView → Bool
  | .negInf => true
  | .real q => decide (q < 0)
  | _ => false

/-- "_x_ is finite" -/
def isReal : NumberView → Bool
  | .real _ | .negZero => true
  | _ => false

section
variable {E : Env M} {L : Locals M} {i : Nat} {x : M.Number} {v : NumberView}

/-- "_x_ is either *+0*𝔽 or *-0*𝔽" -/
theorem test_isZero (hi : local? L i = .num x) (hx : M.numView x = v) :
    test E L (.isOneOf (.var i) [.lit (.number (.rational 0 1)), .lit (.number .negativeZero)]) σ = .ok v.isZero σ := by
  show aboutAll firstIsAmong (andThen (evalAll E L [.lit (.number (.rational 0 1)), .lit (.number .negativeZero)]) (readLocal (local? L i) σ)) = _
  rw [hi]
  show Res.ok (isAmong (Val.num x) [.num (M.numOf (.int 0)), .num M.numNegZero]) σ = _
  unfold isAmong isAmong isAmong
  rw [show isSame (Val.num x : Value M) (.num (M.numOf (.int 0))) = decide (v = .real 0) from numIs_of_view hx view_zero,
    show isSame (Val.num x : Value M) (.num M.numNegZero) = decide (v = .negZero) from numIs_of_view hx M.laws.numView_negZero]
  cases v <;> simp [NumberView.isZero] <;> split <;> simp_all

theorem test_order (op : Notation.Compare) {e f : Exp} {y : M.Number} {b : Bool} (he : eval E L e σ = .ok (.num x) σ) (hf : eval E L f σ = .ok (.num y) σ)
    (h : compareValues (M := M) op (.num x) (.num y) = .ok b) : test E L (.compare op e f) σ = .ok b σ := by
  show aboutAll (compareTwo op) (evalAll E L [e, f] σ) = _
  rw [evalAll_two he hf]
  show Res.ofExcept σ (compareValues op (.num x) (.num y)) = _
  rw [h]; rfl

theorem test_above (hi : local? L i = .num x) (hx : M.numView x = v) : test E L (.compare .gt (.var i) (.lit (.number (.rational 0 1)))) σ = .ok (isAbove v) σ := by
  refine test_order .gt (y := M.numOf (.int 0)) (eval_var hi nofun) rfl (congrArg Except.ok (numLt_of_view view_zero hx ?_))
  cases v <;> simp [NumberView.Lt, isAbove, NumberView.value]

theorem test_below (hi : local? L i = .num x) (hx : M.numView x = v) : test E L (.compare .lt (.var i) (.lit (.number .negativeZero))) σ = .ok (isBelow v) σ := by
  refine test_order .lt (y := M.numNegZero) (eval_var hi nofun) rfl (congrArg Except.ok (numLt_of_view hx M.laws.numView_negZero ?_))
  cases v <;> simp [NumberView.Lt, isBelow, NumberView.value]

end

/-! ## A product and a quotient are one Number -/

theorem mul_unique {v w r r' : NumberView} (h : v.Mul w r) (h' : v.Mul w r') : r = r' := by
  cases v <;> cases w <;> simp only [NumberView.Mul] at h h' <;> first
    | exact h.trans h'.symm
    | (split at h
       · next hz => rw [ite_eq_left hz] at h'; exact h.trans h'.symm
       · next hz => rw [ite_eq_right hz] at h'; exact Binary64.numberValueFor_unique h h')

theorem div_unique {v w r r' : NumberView} (h : v.Div w r) (h' : v.Div w r') : r = r' := by
  cases v <;> cases w <;> simp only [NumberView.Div] at h h' <;> first
    | exact h.trans h'.symm
    | (split at h
       · next hz => rw [ite_eq_left hz] at h'; exact h.trans h'.symm
       · next hz =>
         rw [ite_eq_right hz] at h'
         split at h
         · next hz => rw [ite_eq_left hz] at h'; exact h.trans h'.symm
         · next hz => rw [ite_eq_right hz] at h'; exact Binary64.numberValueFor_unique h h')

theorem add_unique {v w r r' : NumberView} (h : v.Add w r) (h' : v.Add w r') : r = r' := by
  cases v <;> cases w <;> first
    | exact Eq.trans h (Eq.symm h')
    | exact Binary64.numberValueFor_unique h h'

/-- What a law says of two Numbers of these kinds. -/
macro "by_kinds" v:ident w:ident : tactic => `(tactic|
  (cases $v:ident <;> cases $w:ident <;>
    simp_all [NumberView.Mul, NumberView.Div, NumberView.isZero, NumberView.signed, NumberView.isNeg, NumberView.neg, isAbove, isBelow] <;> grind))

/-- x + y = y + x -/
theorem numAdd_comm (x y : M.Number) : M.numAdd x y = M.numAdd y x := by
  have h := M.laws.numView_add x y
  have h' := M.laws.numView_add y x
  refine M.laws.numView_inj _ _ (add_unique (v := M.numView x) (w := M.numView y) h ?_)
  revert h'
  generalize M.numView x = v, M.numView y = w, M.numView (M.numAdd y x) = r
  cases v <;> cases w <;> first
    | exact id
    | (simp only [NumberView.Add, NumberView.value]; rw [Rat.add_comm]; exact id)

/-- x × y = y × x -/
theorem numMul_comm (x y : M.Number) : M.numMul x y = M.numMul y x := by
  have h := M.laws.numView_mul x y
  have h' := M.laws.numView_mul y x
  refine M.laws.numView_inj _ _ (mul_unique (v := M.numView x) (w := M.numView y) h ?_)
  revert h'
  generalize M.numView x = v, M.numView y = w, M.numView (M.numMul y x) = r
  have sign (v w a b : NumberView) : w.signed v a b = v.signed w a b := by unfold NumberView.signed; rw [show (w.isNeg == v.isNeg) = (v.isNeg == w.isNeg) from BEq.comm]
  cases v <;> cases w <;> first
    | exact id
    | (simp only [NumberView.Mul, NumberView.value]; rw [sign, Rat.mul_comm, Bool.or_comm]; exact id)
    | (simp only [NumberView.Mul]; rw [sign]; exact id)

/-! ## The operations -/

/-- A mathematical value, when it is known which rational number it is. -/
theorem math_some {x : Option Math} {q : Rat} (h : x.bind Math.rat? = some q) : ∃ m, x = some m ∧ m.rat? = some q := by
  cases x with
  | none => cases h
  | some m => exact ⟨m, rfl, h⟩

/-- A Number that is neither *NaN* nor an infinity has a mathematical value. -/
theorem finite_of {v : NumberView} (h : v ≠ .nan) (h' : (decide (v = .posInf) || decide (v = .negInf)) = false) : (∃ q, v = .real q) ∨ v = .negZero := by
  cases v <;> simp_all

section
variable {E : Env M} {L : Locals M} {e e' : Exp} {m n s : Math}

/-- An operation on two mathematical values -/
theorem eval_two {p : Notation.Prim} {f : Math → Math → Option Math} (hp : ∀ (E : Env M) (m n : Math), Prim.run p E [.math m, .math n] σ = Prim.defined (f m n) σ)
    (he : eval E L e σ = .ok (.math m) σ) (he' : eval E L e' σ = .ok (.math n) σ) (hs : f m n = some s) : eval E L (.prim p [e, e']) σ = .ok (.math s) σ := by
  rw [eval_prim (evalArgs_two he he'), hp, hs]; rfl

theorem truncate_eq {q : Rat} (h : m.rat? = some q) : m.truncate = some (truncated q) := by
  cases m with
  | int n =>
    cases h
    show some n = some (truncated n)
    unfold truncated
    split
    · rw [← Rat.intCast_neg, Rat.floor_intCast, Int.neg_neg]
    · rw [Rat.floor_intCast]
  | frac p hp => cases h; rfl
  | _ => cases h

/-- truncate(_m_) -/
theorem eval_truncate {q : Rat} (he : eval E L e σ = .ok (.math m) σ) (h : m.rat? = some q) : eval E L (.prim .truncate [e]) σ = .ok (Dates.int (truncated q)) σ := by
  rw [eval_prim (evalArgs_one he rfl)]
  show Prim.defined (m.truncate.map .int) σ = _
  rw [truncate_eq h]; rfl

/-- "_m_ = 0" -/
theorem test_nothing {q : Rat} (he : eval E L e σ = .ok (.math m) σ) (h : m.rat? = some q) : test E L (.compare .eq e (.lit (.math 0 1))) σ = .ok (decide (q = 0)) σ := by
  show aboutAll (compareTwo .eq) (evalAll E L [e, .lit (.math 0 1)] σ) = _
  rw [evalAll_two he (w := .math (.int 0)) rfl]
  show Res.ofExcept σ (compareValues (M := M) .eq (.math m) (.math (.int 0))) = _
  have same : Math.same m (.int 0) = decide (q = 0) := by
    rw [Bool.eq_iff_iff, Math.same_iff, decide_eq_true_eq]
    constructor
    · rintro rfl; cases h; rfl
    · rintro rfl; exact Math.eq_of_rat? h rfl
  cases m <;> exact congrArg (Res.ok · σ) same

/-- Four conditions that all hold -/
theorem test_all {s t u v : Test} (hs : test E L s σ = .ok true σ) (ht : test E L t σ = .ok true σ) (hu : test E L u σ = .ok true σ) (hv : test E L v σ = .ok true σ) :
    test E L (.and [s, t, u, v]) σ = .ok true σ := by
  show ifTrue (ifTrue (ifTrue (ifTrue _ <| test E L v ·) <| test E L u ·) <| test E L t ·) (test E L s σ) = _
  rw [hs]; show ifTrue _ (test E L t σ) = _
  rw [ht]; show ifTrue _ (test E L u σ) = _
  rw [hu]; show ifTrue _ (test E L v σ) = _
  rw [hv]; rfl

/-- 𝔽(_s_) -/
theorem eval_result (he : eval E L e σ = .ok (.math s) σ) : eval E L (.prim .toNumber [e]) σ = .ok (.num (M.numOf s)) σ := by
  rw [eval_prim (evalArgs_one he rfl)]; rfl

end

section
variable (has : HasSteps P)
include has

/-- Number::unaryMinus (§6.1.6.1.1) -/
theorem minus (x : M.Number) : EndsIn P H cx ag σ n%"Number::unaryMinus" [.num x] fun v σ' => v = .num (M.numNeg x) ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"Number::unaryMinus") (by decide)
  refine ⟨_, has.others n%"Number::unaryMinus" (by decide), rfl, rfl, ?_⟩
  refine .branch (at_ 0) (fun E _ => test_num rfl rfl rfl M.laws.numView_nan) (fun h => .ret (at_ 1) (fun E _ => rfl) ⟨congrArg Val.num (eq_of_view M.laws.numView_nan ?_), rfl⟩)
    fun _ => .ret (at_ 2) (fun E _ => rfl) ⟨rfl, rfl⟩
  rw [M.laws.numView_neg, of_decide_eq_true h]; rfl

/-- Number::multiply (§6.1.6.1.4) -/
theorem product (x y : M.Number) : EndsIn P H cx ag σ n%"Number::multiply" [.num x, .num y] fun v σ' => v = .num (M.numMul x y) ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"Number::multiply") (by decide)
  refine ⟨_, has.others n%"Number::multiply" (by decide), rfl, rfl, ?_⟩
  generalize hx : M.numView x = v
  generalize hy : M.numView y = w
  have nan : M.numView (M.numNaN) = .nan := M.laws.numView_nan
  have mul := M.laws.numView_mul x y
  rw [hx, hy] at mul
  have is {r : M.Number} {u : NumberView} (hr : M.numView r = u) (h : v.Mul w u) : Val.num r = Val.num (M.numMul x y) := congrArg Val.num (eq_of_view hr (mul_unique mul h))
  have nx : M.numView (M.numNeg x) = v.neg := by rw [M.laws.numView_neg, hx]
  have ny : M.numView (M.numNeg y) = w.neg := by rw [M.laws.numView_neg, hy]
  refine .branch (at_ 0) (fun E _ => test_or (test_num rfl rfl hx nan) (test_num rfl rfl hy nan)) (fun h => .ret (at_ 1) (fun E _ => rfl) ⟨is nan (by by_kinds v w), rfl⟩) fun h₀ => ?_
  refine .branch (at_ 2) (fun E _ => test_infinite rfl hx) (fun h₁ => ?_) fun h₁ => ?_
  · refine .branch (at_ 3) (fun E _ => test_isZero rfl hy) (fun h₂ => .ret (at_ 4) (fun E _ => rfl) ⟨is nan (by by_kinds v w), rfl⟩) fun h₂ => ?_
    exact .branch (at_ 5) (fun E _ => test_above rfl hy) (fun h₃ => .ret (at_ 6) (fun E _ => rfl) ⟨is hx (by by_kinds v w), rfl⟩)
      fun h₃ => .ret (at_ 7) (fun E _ => rfl) ⟨is nx (by by_kinds v w), rfl⟩
  refine .branch (at_ 8) (fun E _ => test_infinite rfl hy) (fun h₂ => ?_) fun h₂ => ?_
  · refine .branch (at_ 9) (fun E _ => test_isZero rfl hx) (fun h₃ => .ret (at_ 10) (fun E _ => rfl) ⟨is nan (by by_kinds v w), rfl⟩) fun h₃ => ?_
    exact .branch (at_ 11) (fun E _ => test_above rfl hx) (fun h₄ => .ret (at_ 12) (fun E _ => rfl) ⟨is hy (by by_kinds v w), rfl⟩)
      fun h₄ => .ret (at_ 13) (fun E _ => rfl) ⟨is ny (by by_kinds v w), rfl⟩
  refine .branch (at_ 14) (fun E _ => test_isZero rfl hx) (fun h₃ => ?_) fun h₃ => ?_
  · exact .branch (at_ 15) (fun E _ => test_or (test_num rfl rfl hy M.laws.numView_negZero) (test_below rfl hy)) (fun h₄ => .ret (at_ 16) (fun E _ => rfl) ⟨is nx (by by_kinds v w), rfl⟩)
      fun h₄ => .ret (at_ 17) (fun E _ => rfl) ⟨is hx (by by_kinds v w), rfl⟩
  refine .branch (at_ 18) (fun E _ => test_isZero rfl hy) (fun h₄ => ?_) fun h₄ => ?_
  · exact .branch (at_ 19) (fun E _ => test_below rfl hx) (fun h₅ => .ret (at_ 20) (fun E _ => rfl) ⟨is ny (by by_kinds v w), rfl⟩)
      fun h₅ => .ret (at_ 21) (fun E _ => rfl) ⟨is hy (by by_kinds v w), rfl⟩
  have hz : v.isZero = false ∧ w.isZero = false := ⟨h₃, h₄⟩
  have fv := finite_of (v := v) (by by_kinds v w) h₁
  have fw := finite_of (v := w) (by by_kinds v w) h₂
  obtain ⟨m, hm, rm⟩ := math_of hx fv
  obtain ⟨n, hn, rn⟩ := math_of hy fw
  obtain ⟨s, hs, rs⟩ := math_some (Math.rat?_mul rm rn)
  refine .ret (at_ 22) (v := .num (M.numOf s)) (fun E _ => ?_) ⟨is rfl ?_, rfl⟩
  · exact eval_result (eval_two (f := Math.mul) (fun _ _ _ => rfl) (eval_math rfl hm) (eval_math rfl hn) hs)
  · have := M.laws.numView_of s _ rs
    rcases fv with ⟨q, rfl⟩ | rfl <;> rcases fw with ⟨r, rfl⟩ | rfl <;> simp_all [NumberView.Mul, NumberView.isZero, NumberView.value]

/-- Number::divide (§6.1.6.1.5) -/
theorem quotient (x y : M.Number) : EndsIn P H cx ag σ n%"Number::divide" [.num x, .num y] fun v σ' => v = .num (M.numDiv x y) ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"Number::divide") (by decide)
  refine ⟨_, has.others n%"Number::divide" (by decide), rfl, rfl, ?_⟩
  generalize hx : M.numView x = v
  generalize hy : M.numView y = w
  have nan : M.numView (M.numNaN) = .nan := M.laws.numView_nan
  have neg : M.numView (M.numNegZero) = .negZero := M.laws.numView_negZero
  have inf := M.laws.numView_of_inf
  have div := M.laws.numView_div x y
  rw [hx, hy] at div
  have is {r : M.Number} {u : NumberView} (hr : M.numView r = u) (h : v.Div w u) : Val.num r = Val.num (M.numDiv x y) := congrArg Val.num (eq_of_view hr (div_unique div h))
  have nx : M.numView (M.numNeg x) = v.neg := by rw [M.laws.numView_neg, hx]
  refine .branch (at_ 0) (fun E _ => test_or (test_num rfl rfl hx nan) (test_num rfl rfl hy nan)) (fun h => .ret (at_ 1) (fun E _ => rfl) ⟨is nan (by by_kinds v w), rfl⟩) fun h₀ => ?_
  refine .branch (at_ 2) (fun E _ => test_infinite rfl hx) (fun h₁ => ?_) fun h₁ => ?_
  · refine .branch (at_ 3) (fun E _ => test_infinite rfl hy) (fun h₂ => .ret (at_ 4) (fun E _ => rfl) ⟨is nan (by by_kinds v w), rfl⟩) fun h₂ => ?_
    exact .branch (at_ 5) (fun E _ => test_or (test_num rfl rfl hy view_zero) (test_above rfl hy)) (fun h₃ => .ret (at_ 6) (fun E _ => rfl) ⟨is hx (by by_kinds v w), rfl⟩)
      fun h₃ => .ret (at_ 7) (fun E _ => rfl) ⟨is nx (by by_kinds v w), rfl⟩
  refine .branch (at_ 8) (fun E _ => test_num rfl rfl hy inf.1) (fun h₂ => ?_) fun h₂ => ?_
  · exact .branch (at_ 9) (fun E _ => test_or (test_num rfl rfl hx view_zero) (test_above rfl hx)) (fun h₃ => .ret (at_ 10) (fun E _ => rfl) ⟨is view_zero (by by_kinds v w), rfl⟩)
      fun h₃ => .ret (at_ 11) (fun E _ => rfl) ⟨is neg (by by_kinds v w), rfl⟩
  refine .branch (at_ 12) (fun E _ => test_num rfl rfl hy inf.2) (fun h₃ => ?_) fun h₃ => ?_
  · exact .branch (at_ 13) (fun E _ => test_or (test_num rfl rfl hx view_zero) (test_above rfl hx)) (fun h₄ => .ret (at_ 14) (fun E _ => rfl) ⟨is neg (by by_kinds v w), rfl⟩)
      fun h₄ => .ret (at_ 15) (fun E _ => rfl) ⟨is view_zero (by by_kinds v w), rfl⟩
  refine .branch (at_ 16) (fun E _ => test_isZero rfl hx) (fun h₄ => ?_) fun h₄ => ?_
  · refine .branch (at_ 17) (fun E _ => test_isZero rfl hy) (fun h₅ => .ret (at_ 18) (fun E _ => rfl) ⟨is nan (by by_kinds v w), rfl⟩) fun h₅ => ?_
    exact .branch (at_ 19) (fun E _ => test_above rfl hy) (fun h₆ => .ret (at_ 20) (fun E _ => rfl) ⟨is hx (by by_kinds v w), rfl⟩)
      fun h₆ => .ret (at_ 21) (fun E _ => rfl) ⟨is nx (by by_kinds v w), rfl⟩
  refine .branch (at_ 22) (fun E _ => test_num rfl rfl hy view_zero) (fun h₅ => ?_) fun h₅ => ?_
  · exact .branch (at_ 23) (fun E _ => test_above rfl hx) (fun h₆ => .ret (at_ 24) (fun E _ => rfl) ⟨is inf.1 (by by_kinds v w), rfl⟩)
      fun h₆ => .ret (at_ 25) (fun E _ => rfl) ⟨is inf.2 (by by_kinds v w), rfl⟩
  refine .branch (at_ 26) (fun E _ => test_num rfl rfl hy neg) (fun h₆ => ?_) fun h₆ => ?_
  · exact .branch (at_ 27) (fun E _ => test_above rfl hx) (fun h₇ => .ret (at_ 28) (fun E _ => rfl) ⟨is inf.2 (by by_kinds v w), rfl⟩)
      fun h₇ => .ret (at_ 29) (fun E _ => rfl) ⟨is inf.1 (by by_kinds v w), rfl⟩
  have fv := finite_of (v := v) (by by_kinds v w) h₁
  have fw := finite_of (v := w) (by by_kinds v w) (by by_kinds v w)
  have hz : w.value ≠ 0 := by rcases fw with ⟨r, rfl⟩ | rfl <;> simp_all [NumberView.value]
  obtain ⟨m, hm, rm⟩ := math_of hx fv
  obtain ⟨n, hn, rn⟩ := math_of hy fw
  obtain ⟨s, hs, rs⟩ := math_some (Math.rat?_div rm rn hz)
  refine .ret (at_ 30) (v := .num (M.numOf s)) (fun E _ => ?_) ⟨is rfl ?_, rfl⟩
  · exact eval_result (eval_two (f := Math.div) (fun _ _ _ => rfl) (eval_math rfl hm) (eval_math rfl hn) hs)
  · have := M.laws.numView_of s _ rs
    rcases fv with ⟨q, rfl⟩ | rfl <;> rcases fw with ⟨r, rfl⟩ | rfl <;> simp_all [NumberView.Div, NumberView.isZero, NumberView.value]

/-- Number::remainder (§6.1.6.1.6) -/
theorem remainder (x y : M.Number) : EndsIn P H cx ag σ n%"Number::remainder" [.num x, .num y] fun v σ' => v = .num (remainderOf x y) ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"Number::remainder") (by decide)
  refine ⟨_, has.others n%"Number::remainder" (by decide), rfl, rfl, ?_⟩
  generalize hx : M.numView x = v
  generalize hy : M.numView y = w
  have nan : M.numView (M.numNaN) = .nan := M.laws.numView_nan
  refine .branch (at_ 0) (fun E _ => test_or (test_num rfl rfl hx nan) (test_num rfl rfl hy nan)) (fun h => .ret (at_ 1) (fun E _ => rfl) ⟨congrArg Val.num ?_, rfl⟩) fun h₀ => ?_
  · unfold remainderOf; rw [hx, hy]; cases v <;> cases w <;> simp_all
  refine .branch (at_ 2) (fun E _ => test_infinite rfl hx) (fun h => .ret (at_ 3) (fun E _ => rfl) ⟨congrArg Val.num ?_, rfl⟩) fun h₁ => ?_
  · unfold remainderOf; rw [hx, hy]; cases v <;> cases w <;> simp_all
  refine .branch (at_ 4) (fun E _ => test_infinite rfl hy) (fun h => .ret (at_ 5) (fun E _ => rfl) ⟨congrArg Val.num ?_, rfl⟩) fun h₂ => ?_
  · unfold remainderOf; rw [hx, hy]; cases v <;> cases w <;> simp_all
  have fv := finite_of (v := v) (by by_kinds v w) h₁
  have fw := finite_of (v := w) (by by_kinds v w) h₂
  refine .branch (at_ 6) (fun E _ => test_isZero rfl hy) (fun h => .ret (at_ 7) (fun E _ => rfl) ⟨congrArg Val.num ?_, rfl⟩) fun h₃ => ?_
  · unfold remainderOf; rw [hx, hy]; rcases fv with ⟨q, rfl⟩ | rfl <;> rcases fw with ⟨r, rfl⟩ | rfl <;> simp_all
  refine .branch (at_ 8) (fun E _ => test_isZero rfl hx) (fun h => .ret (at_ 9) (fun E _ => rfl) ⟨congrArg Val.num ?_, rfl⟩) fun h₄ => ?_
  · unfold remainderOf; rw [hx, hy]; rcases fv with ⟨q, rfl⟩ | rfl <;> rcases fw with ⟨r, rfl⟩ | rfl <;> simp_all
  have hz : w.value ≠ 0 := by rcases fw with ⟨r, rfl⟩ | rfl <;> simp_all [NumberView.value, NumberView.isZero]
  refine .assert (at_ 10) (fun E _ => test_all (test_finite rfl hx fv) (test_finite rfl hy fw) ((test_not (test_isZero rfl hx)).trans (by rw [h₄]; rfl))
    ((test_not (test_isZero rfl hy)).trans (by rw [h₃]; rfl))) ?_
  obtain ⟨m, hm, rm⟩ := math_of hx fv
  obtain ⟨n, hn, rn⟩ := math_of hy fw
  obtain ⟨s, hs, rs⟩ := math_some (Math.rat?_div rm rn hz)
  obtain ⟨t, ht, rt⟩ := math_some (Math.rat?_mul rn (Math.rat?_int (truncated (v.value / w.value))))
  obtain ⟨r, hr, rr⟩ := math_some (Math.rat?_sub rm rt)
  refine .eval (at_ 11) (v := .math s) (fun E _ => eval_two (f := Math.div) (fun _ _ _ => rfl) (eval_math rfl hm) (eval_math rfl hn) hs) ?_
  refine .eval (at_ 12) (v := Dates.int (truncated (v.value / w.value))) (fun E _ => eval_truncate (eval_var rfl nofun) rs) ?_
  refine .eval (at_ 13) (v := .math r) (fun E _ => eval_two (f := Math.sub) (fun _ _ _ => rfl) (eval_math rfl hm)
    (eval_two (f := Math.mul) (fun _ _ _ => rfl) (eval_math rfl hn) (eval_var rfl nofun) ht) hr) ?_
  have value : remainderOf x y = if v.value - w.value * truncated (v.value / w.value) = 0 ∧ v.value < 0 then M.numNegZero else M.numOf r := by
    rw [← Math.ofRat_of_rat? rr]
    unfold remainderOf
    rw [hx, hy]
    rcases fv with ⟨q, rfl⟩ | rfl <;> rcases fw with ⟨r, rfl⟩ | rfl <;> simp only [h₃, h₄]
  have below : isBelow v = decide (v.value < 0) := by rcases fv with ⟨q, rfl⟩ | rfl <;> rfl
  rw [value]
  refine .branch (at_ 14) (fun E _ => test_and (σ₁ := σ) (σ₂ := σ) (test_nothing (eval_var rfl nofun) rr) (fun _ => test_below rfl hx) fun _ => rfl)
    (fun h => .ret (at_ 15) (fun E _ => rfl) ⟨?_, rfl⟩) fun h => .ret (at_ 16) (fun E _ => eval_result (eval_var rfl nofun)) ⟨?_, rfl⟩
  · rw [below, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    rw [ite_eq_left h]
  · rw [below, Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not] at h
    rw [ite_eq_right (by rintro ⟨a, b⟩; exact h.elim (· a) (· b))]

end

/-! ## 32 bits -/

theorem signed32_eq (n : Int) : Prim.signed32 n = if 2147483648 ≤ n % 4294967296 then n % 4294967296 - 4294967296 else n % 4294967296 := by
  unfold Prim.signed32
  rw [show Int.emod n 4294967296 = n % 4294967296 from rfl]
  split
  · next h => rw [Nat.blt_eq] at h; rw [ite_eq_right (by omega)]
  · next h => rw [← Bool.not_eq_true, Nat.blt_eq] at h; rw [ite_eq_left (by omega)]

theorem signed32_small (n : Int) : (Prim.signed32 n).natAbs ≤ 2 ^ 53 := by rw [signed32_eq]; split <;> omega

theorem signed32_bits (n : Int) : Prim.signed32 n % 4294967296 = n % 4294967296 := by rw [signed32_eq]; split <;> omega

theorem bits32_eq (x : M.Number) : (bits32 x : Int) = wholePart x % 4294967296 := by
  unfold bits32
  rw [show Int.emod (wholePart x) 4294967296 = wholePart x % 4294967296 from rfl]; omega

theorem bits32_small (x : M.Number) : ((bits32 x : Nat) : Int).natAbs ≤ 2 ^ 53 := by rw [bits32_eq]; omega

/-- A Number has no whole part when it is not finite or a zero. -/
theorem wholePart_none {x : M.Number} {v : NumberView} (hx : M.numView x = v) (h : (!isReal v || v.isZero) = true) : wholePart x = 0 := by
  unfold wholePart
  rw [M.laws.numMath_eq, hx]
  cases v with
  | real q =>
    have hq : q = 0 := by simpa [isReal, NumberView.isZero] using h
    subst hq; rfl
  | _ => rfl

section
variable {E : Env M} {L : Locals M} {i : Nat} {x : M.Number} {v : NumberView}

/-- "_x_ is finite" -/
theorem test_isReal (hi : local? L i = .num x) (hx : M.numView x = v) : test E L (.pred .isFinite [.var i]) σ = .ok (isReal v) σ := by
  refine EcmaEngine.ShortcutCorrect.Properties.test_pred (vs := [.num x]) ?_ ?_
  · show andThen (.ok []) (readLocal (local? L i) σ) = _
    rw [hi]; rfl
  · show (match M.numView x with | .real _ | .negZero => Except.ok true | _ => .ok false) = _
    rw [hx]; cases v <;> rfl

/-- ℝ(_x_) of a Number that is an integer -/
theorem eval_whole {n : Int} (hi : local? L i = .num (M.numOf (.int n))) (h : n.natAbs ≤ 2 ^ 53) : eval E L (.prim .toMath [.var i]) σ = .ok (Dates.int n) σ :=
  eval_math (eval_var hi nofun) (Dates.math_int h)

/-- The 32 bits of a Number that ToInt32 has returned -/
theorem eval_bits (hi : local? L i = .num (M.numOf (.int (int32 x)))) : eval E L (.prim .bitString32 [.prim .toMath [.var i]]) σ = .ok (Prim.nat (bits32 x)) σ := by
  rw [eval_prim (evalArgs_one (eval_whole hi (signed32_small _)) rfl)]
  show Res.ok (Dates.int (int32 x % 4294967296)) σ = Res.ok (Dates.int (bits32 x)) σ
  rw [bits32_eq, int32, signed32_bits]

/-- How far a shift goes -/
theorem eval_count (hi : local? L i = .num (M.numOf (.int (bits32 x)))) : eval E L (.prim .modulo [.prim .toMath [.var i], .lit (.math 32 1)]) σ = .ok (Prim.nat (bits32 x % 32)) σ :=
  eval_modulo (b := 32) (by decide) (eval_whole hi (bits32_small x)) rfl

theorem intOfNum_int {n : Int} (h : n.natAbs ≤ 2 ^ 53) : Prim.intOfNum (M.numOf (.int n)) = some n := by
  unfold Prim.intOfNum; rw [Dates.math_int h]

/-- A shift of a Number that is an integer -/
theorem eval_shift {p : Notation.Prim} {f : Int → Nat → Int} {j s : Nat} {n : Int} (hp : ∀ (E : Env M) (vs : List (Value M)), Prim.run p E vs σ = Prim.shift f vs σ)
    (hi : local? L i = .num (M.numOf (.int n))) (hj : local? L j = Prim.nat s) (h : n.natAbs ≤ 2 ^ 53) :
    eval E L (.prim p [.var i, .var j]) σ = .ok (.num (M.numOf (.int (f n s)))) σ := by
  rw [eval_prim (evalArgs_two (eval_var hi nofun) (eval_var hj nofun)), hp]
  show (match Prim.intOfNum (M.numOf (.int n)) with | some n => Prim.pure (.num (M.numOf (.int (f n s)))) σ | none => _) = _
  rw [intOfNum_int h]; rfl

/-- Whether the sign of an operator is the one in the text -/
theorem test_sign (c d : Nat) (hi : local? L i = .text (M.strOfUnits [c])) (hc : c < 128 := by decide) (hd : d < 128 := by decide) :
    test E L (.is (.var i) (.lit (.text [d]))) σ = .ok (Nat.beq c d) σ := by
  have unit : Prim.encode [d] = [d] := by
    unfold Prim.encode
    rw [show Nat.ble d 0xFFFF = true by rw [Nat.ble_eq]; omega]; rfl
  have is : M.strIs (M.strOfUnits [c]) (M.strOfUnits (Prim.encode [d])) = Nat.beq c d := by
    rw [unit, Bool.eq_iff_iff, M.laws.strIs_iff, M.laws.strUnits_of _ (by simp; omega), M.laws.strUnits_of _ (by simp; omega), Nat.beq_eq]
    simp
  exact (test_is (w := .text (M.strOfUnits (Prim.encode [d]))) (eval_var hi nofun) rfl).trans (congrArg (Res.ok · σ) is)

/-- A Number that an algorithm returns in a Completion Record -/
theorem eval_completed {e : Exp} (he : eval E L e σ = .ok (.num x) σ) : eval E L (.asCompletion e) σ = .ok (.normal (.num x)) σ := by
  show toCompletion (eval E L e σ) = _
  rw [he]; rfl

/-- 2^32 and 2^31 -/
theorem eval_power {n : Nat} (hn : n ≤ 32) (bits : 64 ≤ M.limits.bigIntBits) : eval E L (.prim .pow [.lit (.math 2 1), .lit (.math n 1)]) σ = .ok (Dates.int (2 ^ n)) σ :=
  eval_pow (a := 2) (n := n) (by show (log2 2 + 1) * n ≤ 128; rw [show log2 2 = 1 by decide]; omega) bits rfl rfl

end

section
variable (has : HasSteps P) (bits : 64 ≤ M.limits.bigIntBits)
include has bits

/-- ToInt32 (§7.1.6) of a Number -/
theorem to_int32 (x : M.Number) : EndsIn P H cx ag σ n%"ToInt32" [.num x] fun v σ' => v = .normal (.num (M.numOf (.int (int32 x)))) ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"ToInt32") (by decide)
  refine ⟨_, has.others n%"ToInt32" (by decide), rfl, rfl, .gives (at_ 0) (vs := [.num x]) (fun E _ => rfl) (number has.numbers) fun v σ₁ ⟨e, k⟩ => ?_⟩
  subst e; subst k
  refine .unwrap (at_ 1) rfl ?_
  generalize hx : M.numView x = v
  refine .branch (at_ 2) (fun E _ => test_or (test_not (test_isReal rfl hx)) (test_isZero rfl hx)) (fun h => .ret (at_ 3) (fun E _ => rfl) ⟨?_, rfl⟩) fun h => ?_
  · rw [int32, wholePart_none hx h]; rfl
  have fv : (∃ q, v = .real q) ∨ v = .negZero := by cases v <;> simp_all [isReal]
  obtain ⟨m, hm, rm⟩ := math_of hx fv
  have whole : wholePart x = truncated v.value := by unfold wholePart; rw [hm]; show (m.truncate).getD 0 = _; rw [truncate_eq rm]; rfl
  refine .eval (at_ 4) (v := Dates.int (wholePart x)) (fun E _ => by rw [whole]; exact eval_truncate (eval_math rfl hm) rm) ?_
  refine .eval (at_ 5) (v := Dates.int (wholePart x % 4294967296)) (fun E _ => eval_modulo (by decide) (eval_var rfl nofun) (eval_power (n := 32) (by decide) bits)) ?_
  refine .branch (at_ 6) (fun E _ => test_compare .ge (a := wholePart x % 4294967296) (b := 2147483648) (eval_var rfl nofun) (eval_power (n := 31) (by decide) bits))
    (fun h => .ret (at_ 7) (fun E _ => eval_completed (eval_result (eval_sub (a := wholePart x % 4294967296) (b := 4294967296) (eval_var rfl nofun) (eval_power (n := 32) (by decide) bits))))
      ⟨?_, rfl⟩) fun h => .ret (at_ 8) (fun E _ => rfl) ⟨?_, rfl⟩
  · rw [int32, signed32_eq, ite_eq_left (of_decide_eq_true h)]
  · rw [int32, signed32_eq, ite_eq_right (of_decide_eq_false h)]

/-- ToUint32 (§7.1.7) of a Number -/
theorem to_uint32 (x : M.Number) : EndsIn P H cx ag σ n%"ToUint32" [.num x] fun v σ' => v = .normal (.num (M.numOf (.int (bits32 x)))) ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"ToUint32") (by decide)
  refine ⟨_, has.others n%"ToUint32" (by decide), rfl, rfl, .gives (at_ 0) (vs := [.num x]) (fun E _ => rfl) (number has.numbers) fun v σ₁ ⟨e, k⟩ => ?_⟩
  subst e; subst k
  refine .unwrap (at_ 1) rfl ?_
  generalize hx : M.numView x = v
  refine .branch (at_ 2) (fun E _ => test_or (test_not (test_isReal rfl hx)) (test_isZero rfl hx)) (fun h => .ret (at_ 3) (fun E _ => rfl) ⟨?_, rfl⟩) fun h => ?_
  · rw [bits32_eq, wholePart_none hx h]; rfl
  have fv : (∃ q, v = .real q) ∨ v = .negZero := by cases v <;> simp_all [isReal]
  obtain ⟨m, hm, rm⟩ := math_of hx fv
  have whole : wholePart x = truncated v.value := by unfold wholePart; rw [hm]; show (m.truncate).getD 0 = _; rw [truncate_eq rm]; rfl
  refine .eval (at_ 4) (v := Dates.int (wholePart x)) (fun E _ => by rw [whole]; exact eval_truncate (eval_math rfl hm) rm) ?_
  refine .eval (at_ 5) (v := Dates.int (wholePart x % 4294967296)) (fun E _ => eval_modulo (by decide) (eval_var rfl nofun) (eval_power (n := 32) (by decide) bits)) ?_
  exact .ret (at_ 6) (fun E _ => rfl) ⟨by rw [bits32_eq], rfl⟩

/-- Number::bitwiseNOT (§6.1.6.1.2) -/
theorem bit_not (x : M.Number) : EndsIn P H cx ag σ n%"Number::bitwiseNOT" [.num x] fun v σ' => v = .num (M.numOf (.int (-int32 x - 1))) ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"Number::bitwiseNOT") (by decide)
  refine ⟨_, has.others n%"Number::bitwiseNOT" (by decide), rfl, rfl, .gives (at_ 0) (vs := [.num x]) (fun E _ => rfl) (to_int32 has bits x) fun v σ₁ ⟨e, k⟩ => ?_⟩
  subst e; subst k
  refine .must (at_ 1) rfl (.ret (at_ 2) (fun E _ => ?_) ⟨rfl, rfl⟩)
  rw [eval_prim (evalArgs_one (v := .num (M.numOf (.int (int32 x)))) (eval_var rfl nofun) rfl)]
  show (match Prim.intOfNum (M.numOf (.int (int32 x))) with | some n => Prim.pure (.num (M.numOf (.int (-n - 1)))) σ₁ | none => _) = _
  rw [int32, intOfNum_int (signed32_small _)]; rfl

/-- The steps that &, ^ and | have in common (§6.1.6.1.16) -/
theorem bitwise (x y : M.Number) {op : Bits} {sign : Nat} (h : (op, sign) ∈ [(Bits.and, 38), (Bits.xor, 94), (Bits.or, 124)]) :
    EndsIn P H cx ag σ n%"NumberBitwiseOp" [.text (M.strOfUnits [sign]), .num x, .num y] fun v σ' => v = .num (M.numOf (.int (op.value x y))) ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"NumberBitwiseOp") (by decide)
  refine ⟨_, has.others n%"NumberBitwiseOp" (by decide), rfl, rfl, .gives (at_ 0) (vs := [.num x]) (fun E _ => rfl) (to_int32 has bits x) fun v σ₁ ⟨e, k⟩ => ?_⟩
  subst e; subst k
  refine .must (at_ 1) rfl (.gives (at_ 2) (vs := [.num y]) (fun E _ => rfl) (to_int32 has bits y) fun v σ₂ ⟨e, k⟩ => ?_)
  subst e; subst k
  refine .must (at_ 3) rfl ?_
  refine .eval (at_ 4) (v := Prim.nat (bits32 x)) (fun E _ => eval_bits (x := x) rfl) (.eval (at_ 5) (v := Prim.nat (bits32 y)) (fun E _ => eval_bits (x := y) rfl) ?_)
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .yes (at_ 6) (fun E _ => test_sign 38 38 rfl) (.eval (at_ 7) (fun E _ => rfl) (.jump (at_ 8) (.ret (at_ 14) (fun E _ => rfl) ⟨rfl, rfl⟩)))
  · exact .no (at_ 6) (fun E _ => test_sign 94 38 rfl) (.yes (at_ 9) (fun E _ => test_sign 94 94 rfl) (.eval (at_ 10) (fun E _ => rfl)
      (.jump (at_ 11) (.ret (at_ 14) (fun E _ => rfl) ⟨rfl, rfl⟩))))
  · exact .no (at_ 6) (fun E _ => test_sign 124 38 rfl) (.no (at_ 9) (fun E _ => test_sign 124 94 rfl)
      (.assert (at_ 12) (fun E _ => test_sign 124 124 rfl) (.eval (at_ 13) (fun E _ => rfl) (.ret (at_ 14) (fun E _ => rfl) ⟨rfl, rfl⟩))))

/-- Number::bitwiseAND (§6.1.6.1.17) -/
theorem bit_and (x y : M.Number) : EndsIn P H cx ag σ n%"Number::bitwiseAND" [.num x, .num y] fun v σ' => v = .num (M.numOf (.int (Bits.and.value x y))) ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"Number::bitwiseAND") (by decide)
  refine ⟨_, has.others n%"Number::bitwiseAND" (by decide), rfl, rfl, .gives (at_ 0) (vs := [.text (M.strOfUnits [38]), .num x, .num y]) (fun E _ => rfl)
    (bitwise has bits x y (op := .and) (by decide)) fun v σ₁ ⟨e, k⟩ => ?_⟩
  subst e; subst k
  exact .ret (at_ 1) (fun E _ => rfl) ⟨rfl, rfl⟩

/-- Number::bitwiseXOR (§6.1.6.1.18) -/
theorem bit_xor (x y : M.Number) : EndsIn P H cx ag σ n%"Number::bitwiseXOR" [.num x, .num y] fun v σ' => v = .num (M.numOf (.int (Bits.xor.value x y))) ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"Number::bitwiseXOR") (by decide)
  refine ⟨_, has.others n%"Number::bitwiseXOR" (by decide), rfl, rfl, .gives (at_ 0) (vs := [.text (M.strOfUnits [94]), .num x, .num y]) (fun E _ => rfl)
    (bitwise has bits x y (op := .xor) (by decide)) fun v σ₁ ⟨e, k⟩ => ?_⟩
  subst e; subst k
  exact .ret (at_ 1) (fun E _ => rfl) ⟨rfl, rfl⟩

/-- Number::bitwiseOR (§6.1.6.1.19) -/
theorem bit_or (x y : M.Number) : EndsIn P H cx ag σ n%"Number::bitwiseOR" [.num x, .num y] fun v σ' => v = .num (M.numOf (.int (Bits.or.value x y))) ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"Number::bitwiseOR") (by decide)
  refine ⟨_, has.others n%"Number::bitwiseOR" (by decide), rfl, rfl, .gives (at_ 0) (vs := [.text (M.strOfUnits [124]), .num x, .num y]) (fun E _ => rfl)
    (bitwise has bits x y (op := .or) (by decide)) fun v σ₁ ⟨e, k⟩ => ?_⟩
  subst e; subst k
  exact .ret (at_ 1) (fun E _ => rfl) ⟨rfl, rfl⟩

/-- Number::leftShift (§6.1.6.1.9) -/
theorem shift_left (x y : M.Number) : EndsIn P H cx ag σ n%"Number::leftShift" [.num x, .num y] fun v σ' => v = .num (M.numOf (.int (Bits.left.value x y))) ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"Number::leftShift") (by decide)
  refine ⟨_, has.others n%"Number::leftShift" (by decide), rfl, rfl, .gives (at_ 0) (vs := [.num x]) (fun E _ => rfl) (to_int32 has bits x) fun v σ₁ ⟨e, k⟩ => ?_⟩
  subst e; subst k
  refine .must (at_ 1) rfl (.gives (at_ 2) (vs := [.num y]) (fun E _ => rfl) (to_uint32 has bits y) fun v σ₂ ⟨e, k⟩ => ?_)
  subst e; subst k
  refine .must (at_ 3) rfl (.eval (at_ 4) (v := Prim.nat (bits32 y % 32)) (fun E _ => eval_count rfl) (.ret (at_ 5) (fun E _ => ?_) ⟨rfl, rfl⟩))
  exact eval_shift (p := .shiftLeft32) (fun _ _ => rfl) rfl rfl (signed32_small _)

/-- Number::signedRightShift (§6.1.6.1.10) -/
theorem shift_right (x y : M.Number) : EndsIn P H cx ag σ n%"Number::signedRightShift" [.num x, .num y] fun v σ' => v = .num (M.numOf (.int (Bits.right.value x y))) ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"Number::signedRightShift") (by decide)
  refine ⟨_, has.others n%"Number::signedRightShift" (by decide), rfl, rfl, .gives (at_ 0) (vs := [.num x]) (fun E _ => rfl) (to_int32 has bits x) fun v σ₁ ⟨e, k⟩ => ?_⟩
  subst e; subst k
  refine .must (at_ 1) rfl (.gives (at_ 2) (vs := [.num y]) (fun E _ => rfl) (to_uint32 has bits y) fun v σ₂ ⟨e, k⟩ => ?_)
  subst e; subst k
  refine .must (at_ 3) rfl (.eval (at_ 4) (v := Prim.nat (bits32 y % 32)) (fun E _ => eval_count rfl) (.ret (at_ 5) (fun E _ => ?_) ⟨rfl, rfl⟩))
  exact eval_shift (p := .shiftRightSigned32) (fun _ _ => rfl) rfl rfl (signed32_small _)

/-- Number::unsignedRightShift (§6.1.6.1.11) -/
theorem shift_right_zero (x y : M.Number) :
    EndsIn P H cx ag σ n%"Number::unsignedRightShift" [.num x, .num y] fun v σ' => v = .num (M.numOf (.int (Bits.rightZero.value x y))) ∧ σ' = σ := by
  have at_ := has.fetch (a := n%"Number::unsignedRightShift") (by decide)
  refine ⟨_, has.others n%"Number::unsignedRightShift" (by decide), rfl, rfl, .gives (at_ 0) (vs := [.num x]) (fun E _ => rfl) (to_uint32 has bits x) fun v σ₁ ⟨e, k⟩ => ?_⟩
  subst e; subst k
  refine .must (at_ 1) rfl (.gives (at_ 2) (vs := [.num y]) (fun E _ => rfl) (to_uint32 has bits y) fun v σ₂ ⟨e, k⟩ => ?_)
  subst e; subst k
  refine .must (at_ 3) rfl (.eval (at_ 4) (v := Prim.nat (bits32 y % 32)) (fun E _ => eval_count rfl) (.ret (at_ 5) (fun E _ => ?_) ⟨rfl, rfl⟩))
  refine (eval_shift (p := .shiftRightZero32) (fun _ _ => rfl) rfl rfl (bits32_small _)).trans ?_
  have small : Int.emod (bits32 x) 4294967296 = bits32 x := by show (bits32 x : Int) % 4294967296 = _; rw [bits32_eq]; omega
  show Res.ok (Val.num (M.numOf (.int (Int.fdiv (Int.emod (bits32 x) 4294967296) (2 ^ (bits32 y % 32) : Nat))))) σ₂ = _
  rw [small, Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg _), ← Int.natCast_ediv]; rfl

end

end Facts
