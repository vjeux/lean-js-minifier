import Minify.Unknown.Evaluate

/-!
# Calls and returns, under other addresses

What a call runs and with which arguments, and where a result goes (spec 020 FR2).
-/

namespace Minify

open Ecma Ecma.Machine Ecma.Notation

variable {M : Model} {F : Filling M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store} {E : Env M} {L : Locals M}

/-! ## Results and new activations -/

theorem deliver_eq (v : Value M) : ∀ (fs : List (Frame M.toSorts)) (d : Nat),
    deliver (fs.map F.frame) d (F.val v) = (deliver fs d v).map (List.map F.frame)
  | [], _ => rfl
  | .alg id pc L e :: fs, d => by simp only [List.map_cons, Filling.frame, deliver, F.setLocal_locals, Option.map_some]
  | .resumed c e :: fs, _ => deliver_eq v fs e

theorem pad_eq : ∀ (vs : List (Value M)) (n : Nat), initialLocals.pad (vs.map F.val) n = (initialLocals.pad vs n).map F.val
  | [], n => by
    show List.replicate n .absent = (List.replicate n .absent).map F.val
    rw [List.map_replicate]; rfl
  | v :: vs, n => by
    show F.val v :: initialLocals.pad (vs.map F.val) (n - 1) = F.val v :: (initialLocals.pad vs (n - 1)).map F.val
    rw [pad_eq vs (n - 1)]

theorem initialLocals_eq (vs : List (Value M)) (n : Nat) : initialLocals (vs.map F.val) n = F.locals (initialLocals vs n) := congrArg Array.mk (pad_eq vs n)

theorem bindArgs_alike (h : Fills M F R) (lenient : Bool) : ∀ (ps : List ParamMode) (vs : List (Value M)) {σ τ : M.Store}, R σ τ →
    Alike F R (List.map F.val) (bindArgs lenient ps vs σ) (bindArgs lenient ps (vs.map F.val) τ)
  | [], [], _, _, hR => by simp only [bindArgs, List.map_nil]; exact Alike.ok (a := []) hR
  | [], v :: vs, _, _, hR => by
    cases lenient with
    | true => simp only [bindArgs, List.map_cons]; exact Alike.ok (a := []) hR
    | false => simp only [bindArgs, List.map_cons]; exact .fail hR
  | .rest :: ps, vs, σ, τ, hR => by
    have hl := newList_alike h hR (vs.take (vs.length - ps.length))
    simp only [bindArgs, List.length_map, ← List.map_take, ← List.map_drop]
    revert hl
    generalize Prim.newList (vs.take (vs.length - ps.length)) σ = x, Prim.newList ((vs.take (vs.length - ps.length)).map F.val) τ = y
    intro hl
    cases hl with
    | ok hR => exact prependTo_alike (bindArgs_alike h lenient ps _ hR)
    | fail hR => exact .fail hR
    | unknown => exact .unknown
  | .required :: ps, [], _, _, hR => by
    cases lenient with
    | true => simp only [bindArgs, List.map_nil]; exact prependTo_alike (v := .undefined) (bindArgs_alike h true ps [] hR)
    | false => simp only [bindArgs, List.map_nil]; exact .fail hR
  | .optional :: ps, [], _, _, hR => by simp only [bindArgs, List.map_nil]; exact prependTo_alike (v := .absent) (bindArgs_alike h lenient ps [] hR)
  | .required :: ps, v :: vs, _, _, hR => by simp only [bindArgs, List.map_cons]; exact prependTo_alike (bindArgs_alike h lenient ps vs hR)
  | .optional :: ps, v :: vs, _, _, hR => by simp only [bindArgs, List.map_cons]; exact prependTo_alike (bindArgs_alike h lenient ps vs hR)

/-! ## Limits -/

theorem depth?_eq (h : Fills M F R) (hF : F.Pure) (hR : R σ τ) (cx : List Ref) : Act.depth? τ (cx.map F.addr) = Act.depth? σ cx := by
  cases cx with
  | nil => rfl
  | cons c cs =>
    simp only [List.map_cons, Act.depth?, h.field c _ hR]
    generalize M.field σ c n%"depth" = v
    cases v <;> first
      | rfl
      | (rw [hF.sym] <;> rfl)

theorem tooMuch_eq (h : Fills M F R) (hF : F.Pure) (hR : R σ τ) (cx : List Ref) (f : Callee) (vs : List (Value M)) :
    tooMuch τ (cx.map F.addr) f (vs.map F.val) = tooMuch σ cx f vs := by
  cases f <;> try rfl
  rename_i m
  have hd : Act.contextDepth τ (cx.map F.addr) = Act.contextDepth σ cx := by unfold Act.contextDepth; rw [depth?_eq h hF hR, List.length_map]
  simp only [tooMuch, hd]
  generalize Nat.beq m n%"Call" = a, Nat.beq m n%"Construct" = b, Nat.ble M.limits.callDepth (Act.contextDepth σ cx) = c
  -- One of the arguments is the List whose length counts. It is looked at only when it is one.
  have hs := hF.sym
  rcases vs with _ | ⟨u, _ | ⟨v, _ | ⟨w, _ | ⟨x, xs⟩⟩⟩⟩ <;> cases a <;> cases b <;> cases c <;> first
    | rfl
    | (cases v <;> first
        | rfl
        | (simp only [List.map_cons, List.map_nil, Filling.val, h.length _ hR]; done)
        | (simp only [List.map_cons, List.map_nil, hs] <;> rfl))
    | (cases w <;> first
        | rfl
        | (simp only [List.map_cons, List.map_nil, Filling.val, h.length _ hR]; done)
        | (simp only [List.map_cons, List.map_nil, hs] <;> rfl))
    | (cases v <;> cases w <;> first
        | rfl
        | (simp only [List.map_cons, List.map_nil, hs] <;> rfl))

/-- "a newly created" error (§5.2.4.2). -/
theorem newError_alike (h : Fills M F R) (hF : F.Pure) (hR : R σ τ) (c : Name) :
    Alike F R F.val (Machine.Prim.newError E [.enum c] σ) (Machine.Prim.newError (F.env E) [.enum c] τ) := by
  simp only [Machine.Prim.newError, intrinsic_eq h hF hR]
  cases Prim.intrinsic E (c * 2 ^ 80 + n%".prototype") σ with
  | none => exact .fail hR
  | some proto =>
    have hr := h.alloc_ref n%"List" [] hR
    have hs := h.alloc n%"List" [] hR
    have := alloc_alike h hs n%"Object" ([(n%"Prototype", proto), (n%"Extensible", .bool true), (n%"ErrorData", .undefined)] ++
      [(n%"PrivateElements", .list (M.alloc σ n%"List" []).1)]) .obj fun _ => rfl
    simp only [Option.map_some, Prim.createObject]
    show Alike F R F.val (.ok (.obj (M.alloc (M.alloc σ n%"List" []).2 n%"Object" _).1) _) (.ok (.obj (M.alloc (M.alloc τ n%"List" []).2 n%"Object" _).1) _)
    rw [show (M.alloc τ n%"List" []).1 = F.addr (M.alloc σ n%"List" []).1 from hr]
    exact this

/-! ## What a call runs -/

theorem kidArgs_eq (t : Ref) (ks : List ParseNode) : ∀ is : List Nat, (kidArgs (F.addr t) ks is : List (Value M)) = (kidArgs t ks is).map F.val
  | [] => rfl
  | i :: is => by
    simp only [kidArgs, kidArgs_eq t ks is, List.map_cons]
    refine congrArg (· :: _) ?_
    cases nth .absent ks i <;> rfl

/-- The algorithm and its arguments, the addresses changed. -/
def Filling.target (F : Filling M.toSorts) (t : Target M) : Target M := ⟨t.alg, t.args.map F.val, t.lenient⟩

theorem ruleTarget_eq (h : Fills M F R) (hF : F.Pure) (hR : R σ τ) (op : Name) (t : Ref) (args : List (Value M)) (r : Rule) (n : ParseNode) :
    ruleTarget τ op (F.addr t) (args.map F.val) r n = F.target (ruleTarget σ op t args r n) := by
  have hk : (⟨r.proc, .node (F.addr t) n :: kidArgs (F.addr t) n.kids r.kids ++ args.map F.val, false⟩ : Target M) =
      F.target ⟨r.proc, .node t n :: kidArgs t n.kids r.kids ++ args, false⟩ := by
    simp only [Filling.target, List.map_append, List.map_cons, Filling.val, kidArgs_eq]
  unfold ruleTarget
  split
  · rw [h.field t _ hR]
    generalize M.field σ t (evaluationOf n) = v
    cases v with
    | closure a vs => simp only [Filling.val, F.vals_eq, Filling.target]
    | sym s => rw [hF.sym]; exact hk
    | _ => exact hk
  · exact hk

theorem behaviourArgs_eq (P : Machine.Program) (a : AlgId) (this newTarget : Value M) (args : List (Value M)) :
    behaviourArgs P a (F.val this) (F.val newTarget) (args.map F.val) = (behaviourArgs P a this newTarget args).map F.val := by
  unfold behaviourArgs
  split <;> rfl

theorem resolve_eq (h : Fills M F R) (hF : F.Pure) (hR : R σ τ) (f : Callee) (vs : List (Value M)) :
    resolve (F.env E) τ f (vs.map F.val) = (resolve E σ f vs).map F.target := by
  cases f with
  | alg a => rfl
  | method m =>
    rcases vs with _ | ⟨v, vs⟩
    · rfl
    · cases v <;> first
        | rfl
        | (simp only [List.map_cons, hF.sym] <;> rfl)
        | (rename_i r
           simp only [List.map_cons, Filling.val, resolve, h.kind r hR]
           cases M.kind σ r with
           | none => rfl
           | some k =>
             show (match schemaMethod E.prog m 8 k with | some a => _ | none => _) = _
             simp only
             cases schemaMethod E.prog m 8 k <;> rfl)
  | internalMethod m =>
    rcases vs with _ | ⟨v, vs⟩
    · rfl
    · cases v <;> first
        | rfl
        | (simp only [List.map_cons, hF.sym] <;> rfl)
        | (rename_i r
           simp only [List.map_cons, Filling.val, resolve, internalMethodOf_eq h hF hR]
           generalize internalMethodOf E σ r m = w
           cases w with
           | closure a cs => simp only [Filling.val, F.vals_eq, Except.map, Filling.target, List.map_append, List.map_cons]
           | sym s => rw [hF.sym]; rfl
           | _ => rfl)
  | value =>
    rcases vs with _ | ⟨v, vs⟩
    · rfl
    · cases v <;> first
        | rfl
        | (simp only [List.map_cons, hF.sym] <;> rfl)
        | (rename_i a cs
           simp only [List.map_cons, Filling.val, resolve, F.vals_eq]
           show (match isBehaviour E.prog a with | true => _ | false => _) = _
           cases isBehaviour E.prog a with
           | true => rfl
           | false => simp only [Except.map, Filling.target, List.map_append])
  | sdo op =>
    rcases vs with _ | ⟨v, vs⟩
    · rfl
    · cases v <;> first
        | rfl
        | (simp only [List.map_cons, hF.sym] <;> rfl)
        | (rename_i t n
           simp only [List.map_cons, Filling.val, resolve]
           show (match E.prog.sdos.find? op with | some table => _ | none => _) = _
           cases E.prog.sdos.find? op with
           | none => rfl
           | some table =>
             simp only
             cases findRule table n with
             | none => rfl
             | some p => exact congrArg Except.ok (ruleTarget_eq h hF hR op t vs p.1 p.2))
  | builtin =>
    rcases vs with _ | ⟨v, _ | ⟨this, _ | ⟨l, _ | ⟨nt, _ | ⟨x, xs⟩⟩⟩⟩⟩
    · rfl
    · cases v <;> first | rfl | (simp only [List.map_cons, List.map_nil, hF.sym] <;> rfl)
    · cases v <;> first | rfl | (simp only [List.map_cons, List.map_nil, hF.sym] <;> rfl)
    · cases v <;> first
        | rfl
        | (simp only [List.map_cons, List.map_nil, hF.sym] <;> rfl)
        | (cases l <;> first | rfl | (simp only [List.map_cons, List.map_nil, hF.sym] <;> rfl))
    · cases v <;> first
        | rfl
        | (simp only [List.map_cons, List.map_nil, hF.sym] <;> rfl)
        | (rename_i f
           cases l <;> first
             | rfl
             | (simp only [List.map_cons, List.map_nil, hF.sym] <;> rfl)
             | (rename_i l
                simp only [List.map_cons, List.map_nil, Filling.val, resolve, h.field f _ hR, h.elems l hR]
                generalize M.field σ f n%"Behaviour" = w
                cases w with
                | alg a => simp only [Filling.val, Except.map, Filling.target, List.map_cons]
                | closure a cs =>
                  simp only [Filling.val, F.vals_eq, Except.map, Filling.target, List.map_append]
                  rw [← behaviourArgs_eq]; rfl
                | sym s => rw [hF.sym]; rfl
                | _ => rfl))
    · cases v <;> first
        | rfl
        | (simp only [List.map_cons, hF.sym] <;> rfl)
        | (cases l <;> first | rfl | (simp only [List.map_cons, hF.sym] <;> rfl))

end Minify
