import Facts.Conditions

/-!
# Parsing with unknowns

ParseText (§11.1.5) of a text that is known gives one tree, whatever else is unknown, and the rules for its early errors are the same. The text gets a Record of its own in the store, so
only the address of that is another one in each run. Most of these texts are not those of a script: to find out whether a property key is an index the standard parses it as a number.
-/

namespace Facts

open Ecma Ecma.Machine

variable {M : Model} {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store} {E : Env M}

theorem isStrictEval_eq (hF : F.Knows K) (P : Machine.Program) : ∀ fs : List (Frame M.toSorts), isStrictEval P (fs.map F.frame) = isStrictEval P fs
  | [] => rfl
  | f :: _ => says_eq hF P _ _ _ f

theorem parseText_alike (h : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (s : M.Str) (goal : Name) :
    Alike F R F.val (parseText E s goal σ) (parseText (F.env E) s goal τ) := by
  unfold parseText
  rw [show (F.env E).prog = E.prog from rfl, show (F.env E).callers = E.callers.map F.frame from rfl, isStrictEval_eq hF]
  generalize E.prog.parser.parse (Prim.goalOf goal).1 (Prim.goalOf goal).2 (isStrictEval E.prog E.callers) (M.strUnits s) = r
  cases r with
  | ok root =>
    have hr : (M.alloc τ n%"Source Text" [(n%"Text", .text s)]).1 = F.addr (M.alloc σ n%"Source Text" [(n%"Text", .text s)]).1 := h.alloc_ref n%"Source Text" [(n%"Text", .text s)] hR
    have hs : R (M.alloc σ n%"Source Text" [(n%"Text", .text s)]).2 (M.alloc τ n%"Source Text" [(n%"Text", .text s)]).2 := h.alloc n%"Source Text" [(n%"Text", .text s)] hR
    show Alike F R F.val
      (.ok (.node (M.alloc σ n%"Source Text" [(n%"Text", .text s)]).1 root) (M.setField (M.alloc σ n%"Source Text" [(n%"Text", .text s)]).2 (M.alloc σ n%"Source Text" [(n%"Text", .text s)]).1 n%"Root"
        (.node (M.alloc σ n%"Source Text" [(n%"Text", .text s)]).1 root)))
      (.ok (.node (M.alloc τ n%"Source Text" [(n%"Text", .text s)]).1 root) (M.setField (M.alloc τ n%"Source Text" [(n%"Text", .text s)]).2 (M.alloc τ n%"Source Text" [(n%"Text", .text s)]).1 n%"Root"
        (.node (M.alloc τ n%"Source Text" [(n%"Text", .text s)]).1 root)))
    rw [hr]
    exact .ok (h.setField _ _ (.node _ root) hs)
  | error e => cases e with
    | syntaxError => exact Alike.ok (a := (.enum n%"syntax-error" : Value M)) hR
    | _ => exact .fail

theorem parseValues_alike (h : Fills M F R) (hF : F.Knows K) {x y : Res M (List (Value M))} (hx : Alike F R (List.map F.val) x y) :
    Alike F R F.val (parseValues E x) (parseValues (F.env E) y) := by
  cases hx with
  | fail => exact .fail
  | @ok vs σ τ hR =>
    rcases vs with _ | ⟨v, _ | ⟨g, _ | ⟨w, ws⟩⟩⟩
    · exact .fail
    · cases v <;> exact .fail
    · cases g <;> first
        | (cases v <;> exact .fail)
        | skip
      next goal =>
      -- a text that is neither a String nor a sequence of code points yet
      have made (hv : ∀ cs, Prim.codePointsVal σ v = some cs → Prim.codePointsVal τ (F.val v) = some cs) : Alike F R F.val
          (match Prim.codePointsVal σ v with
            | some cps => match isUnitPattern goal || Prim.codePointsOf (Prim.encode cps) == cps with
              | true => parseText E (M.strOfUnits (Prim.encode cps)) goal σ
              | false => .fail (.unsupported n%"surrogate code points") σ
            | none => .fail (.stuck n%"source text") σ)
          (match Prim.codePointsVal τ (F.val v) with
            | some cps => match isUnitPattern goal || Prim.codePointsOf (Prim.encode cps) == cps with
              | true => parseText (F.env E) (M.strOfUnits (Prim.encode cps)) goal τ
              | false => .fail (.unsupported n%"surrogate code points") τ
            | none => .fail (.stuck n%"source text") τ) := by
        cases hc : Prim.codePointsVal σ v with
        | none => exact .fail
        | some cs =>
          simp only [hv cs hc]
          split
          · exact parseText_alike h hF hR _ goal
          · exact .fail
      cases v <;> first
        | exact parseText_alike h hF hR _ goal
        | exact made fun _ => codePointsVal_sound h hR
        | exact .fail
    · cases v <;> first
        | exact .fail
        | (cases g <;> exact .fail)

/-! ## Early errors -/

theorem kidArgs_eq (t : Ref) (ks : List ParseNode) : ∀ is : List Nat, (kidArgs (F.addr t) ks is : List (Value M)) = (kidArgs t ks is).map F.val
  | [] => rfl
  | i :: is => by
    simp only [kidArgs, kidArgs_eq t ks is, List.map_cons]
    refine congrArg (· :: _) ?_
    cases nth .absent ks i <;> rfl

theorem closuresFor_eq (tree : Ref) (n : ParseNode) : ∀ rs : List Rule, (closuresFor tree n rs : List (Value M)).map F.val = closuresFor (F.addr tree) n rs
  | [] => rfl
  | r :: rs => by
    simp only [closuresFor]
    split
    · rw [List.map_cons, closuresFor_eq tree n rs, kidArgs_eq (F := F)]
      refine congrArg (· :: _) ?_
      show Val.closure r.proc (F.vals _) = _
      rw [F.vals_eq]; rfl
    · exact closuresFor_eq tree n rs

theorem earlyErrorClosures_eq (P : Machine.Program) (tree : Ref) : ∀ ns : List ParseNode,
    (earlyErrorClosures P tree ns : List (Value M)).map F.val = earlyErrorClosures P (F.addr tree) ns
  | [] => rfl
  | n :: ns => by
    simp only [earlyErrorClosures]
    split
    · rw [List.map_append, closuresFor_eq, earlyErrorClosures_eq P tree ns]
    · exact earlyErrorClosures_eq P tree ns

theorem earlyErrorsOf_alike (P : Machine.Program) {x y : Res M (Value M)} (hx : Alike F R F.val x y) : Alike F R F.val (earlyErrorsOf P x) (earlyErrorsOf P y) := by
  cases hx with
  | fail => exact .fail
  | @ok v σ τ hR => cases v with
    | node t n =>
      have := Alike.ok (F := F) (to := F.val) (a := (.rest (earlyErrorClosures P t (n.earlyErrorNodes false [])) : Value M)) hR
      rw [show F.val (.rest (earlyErrorClosures P t (n.earlyErrorNodes false []))) = .rest (earlyErrorClosures P (F.addr t) (n.earlyErrorNodes false [])) from
        congrArg Val.rest ((F.vals_eq _).trans (earlyErrorClosures_eq P t _))] at this
      exact this
    | _ => exact .fail

end Facts
