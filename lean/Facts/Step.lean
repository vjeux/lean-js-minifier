import Facts.Actions

/-!
# The step with unknowns

`Knowledge.step` takes a step of lean-web's machine in a configuration in which some values are not known. Where it goes on, the machine goes on alike from every
configuration that has values in their place, wherever its cells are (`step_goes`). Where a step has no proof, or would have to look into an unknown, it stops, and
nothing is said (spec 025 FR2).

The run with unknowns can have a host of its own, since what a page shows can be unknown, too. `HostGoes` says what the two hosts have to do with each other.
-/

namespace Facts

open Ecma Ecma.Machine Ecma.Notation

variable {M : Model} {F : Filling M.toSorts} {K : Knowledge M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store} {E : Env M}

/-- The configuration `d` is `c` with its unknowns filled in, and its cells where they really are. `HR` says what the states of the hosts have to do with each other, after
how many steps of each run: no program can read these numbers, but a host may write them beside what it logs. -/
structure Under {H H' : HostOps M} (F : Filling M.toSorts) (R : M.Store → M.Store → Prop) (HR : Nat → Nat → H.State → H'.State → Prop) (c : Config M H) (d : Config M H') :
    Prop where
  frames : d.frames = c.frames.map F.frame
  context : d.context = c.context.map F.addr
  agent : d.agent = F.addr c.agent
  store : R c.store d.store
  host : HR c.steps d.steps c.host d.host

/-- When `x` goes on, ends or asks for a choice, `y` does so alike. `to` says of a choice of the real host which one of the other host stands for it. That can depend on what
both hosts keep, which says what can happen now, and on the filling: a text that somebody types is a choice of the real host, and here an unknown. -/
structure Goes {H H' : HostOps M} (to : H.State → H'.State → H'.Choice → H.Choice → Prop) (F : Filling M.toSorts) (R : M.Store → M.Store → Prop) (HR : Nat → Nat → H.State → H'.State → Prop)
    (x : StepResult M H) (y : StepResult M H') : Prop where
  next : ∀ c, x = .next c → ∃ d, y = .next d ∧ Under F R HR c d
  needs : ∀ c f, x = .needs c f → ∃ d g, y = .needs d g ∧
    ∀ ch x, to c.host d.host ch x → (f x = none ∧ g ch = none) ∨ ∃ c' d', f x = some c' ∧ g ch = some d' ∧ Under F R HR c' d'
  done : ∀ v c, x = .done v c → ∃ d, y = .done (F.val v) d ∧ Under F R HR c d

/-- What an operation of the one host answers, and what that of the real one does. -/
inductive AnswersAlike {State State' Choice Choice' : Type} (to : Choice' → Choice → Prop) (F : Filling M.toSorts) (R : M.Store → M.Store → Prop) (HR : State → State' → Prop) :
    HostAnswer M State Choice → HostAnswer M State' Choice' → Prop where
  | value {v : Value M} {σ τ : M.Store} {s : State} {t : State'} (hR : R σ τ) (hh : HR s t) : AnswersAlike to F R HR (.value v σ s) (.value (F.val v) τ t)
  | call {a : AlgId} {args : List (Value M)} {σ τ : M.Store} {s : State} {t : State'} (hR : R σ τ) (hh : HR s t) :
      AnswersAlike to F R HR (.call a args σ s) (.call a (args.map F.val) τ t)
  | choose {f : Choice → Option (Value M × M.Store × State)} {g : Choice' → Option (Value M × M.Store × State')}
      (h : ∀ ch x, to ch x → (f x = none ∧ g ch = none) ∨ ∃ v σ τ s t, f x = some (v, σ, s) ∧ g ch = some (F.val v, τ, t) ∧ R σ τ ∧ HR s t) :
      AnswersAlike to F R HR (.choose f) (.choose g)
  | stop {why : Stop} {y : HostAnswer M State' Choice'} : AnswersAlike to F R HR (.stop why) y

/-- The operations of the one host do what those of the real one do. They are asked at the next step of each run. -/
def HostGoes (H H' : HostOps M) (to : H.State → H'.State → H'.Choice → H.Choice → Prop) (F : Filling M.toSorts) (R : M.Store → M.Store → Prop) (HR : Nat → Nat → H.State → H'.State → Prop) : Prop :=
  ∀ {a : AlgId} {args : List (Value M)} {σ τ : M.Store} {s : H.State} {t : H'.State} (k k' : Nat), R σ τ → HR k k' s t →
    AnswersAlike (to s t) F R (HR (k + 1) (k' + 1)) (H.op a args (k + 1) σ s) (H'.op a (args.map F.val) (k' + 1) τ t)

/-- The relation of the hosts goes on with the steps, however many the real run takes. -/
def Lasts {S S' : Type} (HR : Nat → Nat → S → S' → Prop) : Prop := ∀ {k k' s t} (j : Nat), HR k k' s t → HR (k + 1) (k' + 1 + j) s t

/-! ## Searches -/

/-- `seekNext` with unknowns. -/
def Knowledge.seekNext (K : Knowledge M.toSorts) (E : Env M) (c : Test) (x r : Nat) : (most : Nat) → Locals M → M.Store → Res M (Sought × Locals M)
  | 0, L, σ => .ok (.more, L) σ
  | most + 1, L, σ => match (local? L r).visit with
    | some (some (v, rest)) => match K.test E (setLocal (setLocal L r rest) x v) c σ with
      | .ok true σ => .ok (.found, setLocal (setLocal L r rest) x v) σ
      | .ok false σ => K.seekNext E c x r most (setLocal (setLocal L r rest) x v) σ
      | .fail why σ => .fail why σ
    | some none => .ok (.nothing, L) σ
    | none => .fail (.stuck n%"not a List") σ

/-- `seek` with unknowns. -/
def Knowledge.seek (K : Knowledge M.toSorts) (E : Env M) (c : Test) (x : Nat) (wanted : Bool) : List (Value M) → Locals M → M.Store → Res M (Option (Value M))
  | [], _, σ => .ok none σ
  | v :: vs, L, σ => match K.test E (setLocal L x v) c σ with
    | .ok b σ => match b, wanted with
      | true, true | false, false => .ok (some v) σ
      | _, _ => K.seek E c x wanted vs (setLocal L x v) σ
    | .fail why σ => .fail why σ

/-- `seekOne` with unknowns. -/
def Knowledge.seekOne (K : Knowledge M.toSorts) (E : Env M) (c : Test) (x : Nat) : List (Value M) → Option (Value M) → Locals M → M.Store → Res M (Option (Value M))
  | [], found, _, σ => .ok found σ
  | v :: vs, found, L, σ => match K.test E (setLocal L x v) c σ with
    | .ok true σ => match found with
      | some _ => .ok none σ
      | none => K.seekOne E c x vs (some v) (setLocal L x v) σ
    | .ok false σ => K.seekOne E c x vs found (setLocal L x v) σ
    | .fail why σ => .fail why σ

/-- `seekFirst` with unknowns. -/
def Knowledge.seekFirst (K : Knowledge M.toSorts) (E : Env M) (c : Test) (x : Nat) : List (Value M) → Locals M → M.Store → Res M (Bool × Locals M)
  | [], L, σ => .ok (false, L) σ
  | v :: vs, L, σ => match K.test E (setLocal L x v) c σ with
    | .ok true σ => .ok (true, setLocal L x v) σ
    | .ok false σ => K.seekFirst E c x vs (setLocal L x v) σ
    | .fail why σ => .fail why σ

def Knowledge.lookFor (K : Knowledge M.toSorts) (E : Env M) (L : Locals M) (what : Search) (x : Nat) (xs : Exp) (c : Test) (σ : M.Store) : Res M (Option (Value M)) :=
  match allElements (K.eval E L (.elements xs) σ) with
  | .ok vs σ => match what with
    | .any | .the => K.seek E c x true vs L σ
    | .all => K.seek E c x false vs L σ
    | .one => K.seekOne E c x vs none L σ
  | .fail why σ => .fail why σ

def Knowledge.lookForFirst (K : Knowledge M.toSorts) (E : Env M) (L : Locals M) (x rest : Nat) (xs : Exp) (c : Test) (σ : M.Store) : Res M (Bool × Locals M) :=
  match K.eval E L (.elements xs) σ with
  | .ok v σ => match itemsOf v with
    | some (vs, left) => withLeft rest left (K.seekFirst E c x vs L σ)
    | none => .fail (.stuck n%"not a List") σ
  | .fail why σ => .fail why σ

/-! ## The step -/

section
variable (K : Knowledge M.toSorts) {H : HostOps M} (alg : AlgId) (pc : Nat) (L : Locals M) (dst : Nat) (fs : List (Frame M.toSorts)) (cx : List Ref) (ag : Ref) (h : H.State) (k : Nat) (p : StepPath)

/-- What has no proof here. -/
def refuse (σ : M.Store) : StepResult M H := .stop (.unsupported n%"#unknown") ⟨.alg alg pc L dst :: fs, cx, ag, σ, h, k⟩

/-- `act` -/
def Knowledge.actOn (a : Action) (E : Env M) : Res M (List (Value M)) → StepResult M H
  | .ok vs σ => acted alg pc L dst fs cx ag h k p (K.act a E vs σ cx)
  | .fail _ σ => refuse alg pc L dst fs cx ag h k σ

/-- Run the target of a call. What something stands for in place of its steps is refused. -/
def Knowledge.enter (P : Machine.Program) (H : HostOps M) (h : H.State) (d : Nat) (σ₀ σ : M.Store) (t : Target M) : StepResult M H :=
  match P.def? t.alg with
  | some (.proc q) => match q.shortcut with
    | none => started alg pc L dst fs cx ag h k p q d (bindArgs t.lenient q.params t.args σ)
    | some _ => refuse alg pc L dst fs cx ag h k σ
  | some .host => answered alg pc L dst fs cx ag k p P d σ₀ h (H.op t.alg t.args k σ h)
  | none => refuse alg pc L dst fs cx ag h k σ

/-- `call` -/
def Knowledge.callWith (E : Env M) (H : HostOps M) (h : H.State) (d : Nat) (f : Callee) (σ₀ : M.Store) : Res M (List (Value M)) → StepResult M H
  | .ok vs σ => match tooMuch σ cx f vs with
    | some which => refused alg pc L dst fs cx ag h k p which d (callError E which alg σ)
    | none => match resolve E σ f vs with
      | .ok t => Knowledge.enter alg pc L dst fs cx ag k p E.prog H h d σ₀ σ t
      | .error _ => refuse alg pc L dst fs cx ag h k σ
  | .fail _ σ => refuse alg pc L dst fs cx ag h k σ

/-- Run one instruction. -/
def Knowledge.exec (H : HostOps M) (h : H.State) (E : Env M) (σ : M.Store) : Instr → StepResult M H
  | .eval d e => putIn alg pc L dst fs cx ag h k p d (K.eval E L e σ)
  | .setField r f e => putInField alg pc L dst fs cx ag h k p f (K.evalAll E L [r, e] σ)
  | .setElem l i e => putInList alg pc L dst fs cx ag h k p (K.evalAll E L [l, i, e] σ)
  | .act a args => K.actOn alg pc L dst fs cx ag h k p a E (K.evalArgs E L args σ)
  | .call d f args => Knowledge.callWith alg pc L dst fs cx ag k p E H h d f σ (K.evalArgs E L args σ)
  | .ret e => returned alg pc L dst fs cx ag h k p (K.eval E L e σ)
  | .returnIfAbrupt d e => unwrapped alg pc L dst fs cx ag h k p d (K.eval E L e σ)
  | .mustBeNormal d e => normalOnly alg pc L dst fs cx ag h k p d (K.eval E L e σ)
  | .jump skip => .next ⟨.alg alg (pc + 1 + skip) L dst :: fs, cx, ag, σ, h, k⟩
  | .loop back => .next ⟨.alg alg (pc - back) L dst :: fs, cx, ag, σ, h, k⟩
  | .branch t skip => branchOn alg pc L dst fs cx ag h k p skip (K.test E L t σ)
  | .next x r skip => nextOf alg pc L dst fs cx ag h k p x r skip σ (local? L r)
  | .nextSuch x r c skip => nextFound alg pc L dst fs cx ag h k p skip (K.seekNext E c x r mostInAStep L σ)
  | .first x r xs c skip => firstFound alg pc L dst fs cx ag h k p skip (K.lookForFirst E L x r xs c σ)
  | .search what d x xs c => searched alg pc L dst fs cx ag h k p what d x (K.lookFor E L what x xs c σ)
  | .assert t => assertThat alg pc L dst fs cx ag h k p (K.test E L t σ)
  | .resume .. | .suspend .. | .unsupported _ => refuse alg pc L dst fs cx ag h k σ

end

/-- One step with unknowns. A throw at a limit is seen by the program, and it isn't covered. -/
def Knowledge.step (K : Knowledge M.toSorts) (P : Machine.Program) (H : HostOps M) (c : Config M H) : StepResult M H :=
  match c with
  | ⟨.alg alg pc L dst :: fs, cx, ag, σ, h, k⟩ => match fetch P alg pc with
    | some ⟨p, i⟩ => K.exec alg pc L dst fs cx ag (k + 1) p H h ⟨P, fs, cx, ag⟩ σ i
    | none => refuse alg pc L dst fs cx ag h k σ
  | ⟨fs, cx, ag, σ, h, k⟩ => .stop (.unsupported n%"#unknown") ⟨fs, cx, ag, σ, h, k⟩

/-! ## Each instruction goes on alike -/

section
variable {H H' : HostOps M} {to : H.State → H'.State → H'.Choice → H.Choice → Prop} {HR : Nat → Nat → H.State → H'.State → Prop} {h : H.State} {h' : H'.State}

theorem next_goes {c : Config M H} {d : Config M H'} (hu : Under F R HR c d) : Goes to F R HR (.next c) (.next d) where
  next _ hc := by cases hc; exact ⟨d, rfl, hu⟩
  needs _ _ hc := by cases hc
  done _ _ hc := by cases hc

theorem stop_goes {why : Stop} {c : Config M H} {y : StepResult M H'} : Goes to F R HR (.stop why c) y :=
  .mk (fun _ hc => by cases hc) (fun _ _ hc => by cases hc) (fun _ _ hc => by cases hc)

variable (alg : AlgId) (pc : Nat) (L : Locals M) (dst : Nat) (fs : List (Frame M.toSorts)) (cx : List Ref) (ag : Ref) (k k' : Nat) (p : StepPath)

theorem goOn_goes (hR : R σ τ) (hh : HR k k' h h') :
    Goes to F R HR (goOn alg pc L dst fs ag h k cx σ) (goOn alg pc (F.locals L) dst (fs.map F.frame) (F.addr ag) h' k' (cx.map F.addr) τ) :=
  next_goes ⟨rfl, rfl, rfl, hR, hh⟩

theorem goOnWith_goes (hR : R σ τ) (hh : HR k k' h h') (d : Nat) (v : Value M) :
    Goes to F R HR (goOnWith alg pc L dst fs cx ag h k d v σ)
      (goOnWith alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' d (F.val v) τ) :=
  next_goes ⟨by simp only [List.map_cons, Filling.frame, F.setLocal_locals], rfl, rfl, hR, hh⟩

theorem returnValue_goes (hR : R σ τ) (hh : HR k k' h h') (v : Value M) :
    Goes to F R HR (returnValue dst fs cx ag h k v σ) (returnValue dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' (F.val v) τ) := by
  unfold returnValue
  rw [deliver_eq]
  cases deliver fs dst v with
  | none => exact .mk (fun _ hc => by cases hc) (fun _ _ hc => by cases hc) (fun _ _ hc => by cases hc; exact ⟨_, rfl, ⟨rfl, rfl, rfl, hR, hh⟩⟩)
  | some fs => exact next_goes ⟨rfl, rfl, rfl, hR, hh⟩

theorem putIn_goes (hh : HR k k' h h') (d : Nat) {x y : Res M (Value M)} (hx : Alike F R F.val x y) :
    Goes to F R HR (putIn alg pc L dst fs cx ag h k p d x) (putIn alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p d y) := by
  cases hx with
  | ok hR => exact goOnWith_goes alg pc L dst fs cx ag k k' hR hh d _
  | fail => exact stop_goes

theorem putInField_goes (hs : Fills M F R) (hh : HR k k' h h') (f : Name) {x y : Res M (List (Value M))} (hx : Alike F R (List.map F.val) x y) :
    Goes to F R HR (putInField alg pc L dst fs cx ag h k p f x) (putInField alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p f y) := by
  cases hx with
  | fail => exact stop_goes
  | @ok vs σ τ hR =>
    rcases vs with _ | ⟨v, _ | ⟨w, _ | ⟨x, xs⟩⟩⟩
    · exact stop_goes
    · cases v <;> exact stop_goes
    · cases v with
      | record r => exact goOn_goes alg pc L dst fs cx ag k k' (hs.setField r f w hR) hh
      | obj r =>
        simp only [List.map_cons, List.map_nil, Filling.val, putInField, hs.field r f hR, isThere_eq]
        cases isThere (M.field σ r f) with
        | true => exact goOn_goes alg pc L dst fs cx ag k k' (hs.setField r f w hR) hh
        | false => exact stop_goes
      | _ => exact stop_goes
    · cases v <;> exact stop_goes

theorem putInList_goes (hs : Fills M F R) (hF : F.Knows K) (hh : HR k k' h h') {x y : Res M (List (Value M))} (hx : Alike F R (List.map F.val) x y) :
    Goes to F R HR (putInList alg pc L dst fs cx ag h k p x) (putInList alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p y) := by
  cases hx with
  | fail => exact stop_goes
  | @ok vs σ τ hR =>
    rcases vs with _ | ⟨l, _ | ⟨i, _ | ⟨v, _ | ⟨x, xs⟩⟩⟩⟩
    · exact stop_goes
    · exact stop_goes
    · cases i <;> first | exact stop_goes | (rename_i a; cases a <;> first | exact stop_goes | (rename_i n; cases n <;> exact stop_goes))
    · cases i with
      | math a => cases a with
        | int n => cases n with
          | ofNat n =>
            simp only [List.map_cons, List.map_nil, Filling.val, putInList, elements?_eq hF]
            cases elements? l with
            | none => exact stop_goes
            | some r =>
              simp only [Option.map_some, hs.length r hR]
              cases Nat.blt n (M.length σ r) with
              | true => exact goOn_goes alg pc L dst fs cx ag k k' (hs.setElem r n v hR) hh
              | false => exact stop_goes
          | negSucc n => exact stop_goes
        | _ => exact stop_goes
      | _ => exact stop_goes
    · cases i <;> first | exact stop_goes | (rename_i a; cases a <;> first | exact stop_goes | (rename_i n; cases n <;> exact stop_goes))

theorem started_goes (hh : HR k k' h h') (q : Proc) (d : Nat) {x y : Res M (List (Value M))} (hx : Alike F R (List.map F.val) x y) :
    Goes to F R HR (started alg pc L dst fs cx ag h k p q d x) (started alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p q d y) := by
  cases hx with
  | fail => exact stop_goes
  | ok hR => exact next_goes ⟨by simp only [List.map_cons, Filling.frame, initialLocals_eq], rfl, rfl, hR, hh⟩

theorem returned_goes (hh : HR k k' h h') {x y : Res M (Value M)} (hx : Alike F R F.val x y) :
    Goes to F R HR (returned alg pc L dst fs cx ag h k p x) (returned alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p y) := by
  cases hx with
  | fail => exact stop_goes
  | ok hR => exact returnValue_goes dst fs cx ag k k' hR hh _

theorem unwrapped_goes (hh : HR k k' h h') (d : Nat) {x y : Res M (Value M)} (hx : Alike F R F.val x y) :
    Goes to F R HR (unwrapped alg pc L dst fs cx ag h k p d x) (unwrapped alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p d y) := by
  cases hx with
  | fail => exact stop_goes
  | @ok v σ τ hR => cases v with
    | completion t v w =>
      simp only [Filling.val, unwrapped]
      cases Nat.beq t n%"normal" with
      | true => exact goOnWith_goes alg pc L dst fs cx ag k k' hR hh d v
      | false => exact returnValue_goes dst fs cx ag k k' hR hh (.completion t v w)
    | _ => exact stop_goes

theorem normalOnly_goes (hh : HR k k' h h') (d : Nat) {x y : Res M (Value M)} (hx : Alike F R F.val x y) :
    Goes to F R HR (normalOnly alg pc L dst fs cx ag h k p d x) (normalOnly alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p d y) := by
  cases hx with
  | fail => exact stop_goes
  | @ok v σ τ hR => cases v with
    | completion t v w =>
      simp only [Filling.val, normalOnly]
      cases Nat.beq t n%"normal" with
      | true => exact goOnWith_goes alg pc L dst fs cx ag k k' hR hh d v
      | false => cases limitOf t w <;> exact stop_goes
    | _ => exact stop_goes

theorem branchOn_goes (hh : HR k k' h h') (skip : Nat) {x y : Res M Bool} (hx : Alike F R id x y) :
    Goes to F R HR (branchOn alg pc L dst fs cx ag h k p skip x) (branchOn alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p skip y) := by
  cases hx with
  | fail => exact stop_goes
  | ok hR =>
    rename_i b _ _
    cases b with
    | true => exact goOn_goes alg pc L dst fs cx ag k k' hR hh
    | false => exact next_goes ⟨rfl, rfl, rfl, hR, hh⟩

theorem assertThat_goes (hh : HR k k' h h') {x y : Res M Bool} (hx : Alike F R id x y) :
    Goes to F R HR (assertThat alg pc L dst fs cx ag h k p x) (assertThat alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p y) := by
  cases hx with
  | fail => exact stop_goes
  | ok hR =>
    rename_i b _ _
    cases b with
    | true => exact goOn_goes alg pc L dst fs cx ag k k' hR hh
    | false => exact stop_goes

theorem nextOf_goes (hF : F.Knows K) (hR : R σ τ) (hh : HR k k' h h') (x r skip : Nat) (v : Value M) :
    Goes to F R HR (nextOf alg pc L dst fs cx ag h k p x r skip σ v)
      (nextOf alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p x r skip τ (F.val v)) := by
  unfold nextOf
  split
  · next w rest hv =>
    rw [hF.visit hv]
    simp only [Option.map_some, F.setLocal_locals]
    exact goOnWith_goes alg pc (setLocal L r rest) dst fs cx ag k k' hR hh x w
  · next hv => rw [hF.visit hv]; exact next_goes ⟨rfl, rfl, rfl, hR, hh⟩
  · exact stop_goes

theorem acted_goes (hh : HR k k' h h') {x y : Acted M} (hx : AlikeA F R x y) :
    Goes to F R HR (acted alg pc L dst fs cx ag h k p x) (acted alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p y) := by
  cases hx with
  | ok hR => exact goOn_goes alg pc L dst fs _ ag k k' hR hh
  | fail => exact stop_goes

theorem actOn_goes (hs : Fills M F R) (hF : F.Knows K) (hh : HR k k' h h') {a : Action} {x y : Res M (List (Value M))} (hx : Alike F R (List.map F.val) x y) :
    Goes to F R HR (K.actOn alg pc L dst fs cx ag h k p a E x)
      (Machine.actOn alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p a (F.env E) y) := by
  cases hx with
  | ok hR => exact acted_goes alg pc L dst fs cx ag k k' p hh (act_alike hs hF hR a _ cx)
  | fail => exact stop_goes

theorem seekNext_alike (hs : Fills M F R) (hF : F.Knows K) (c : Test) (x r : Nat) : ∀ (most : Nat) (L : Locals M) {σ τ : M.Store}, R σ τ →
    Alike F R (fun q : Sought × Locals M => (q.1, F.locals q.2)) (K.seekNext E c x r most L σ) (Machine.seekNext (F.env E) c x r most (F.locals L) τ)
  | 0, L, _, _, hR => Alike.ok (a := (Sought.more, L)) hR
  | most + 1, L, σ, τ, hR => by
    unfold Knowledge.seekNext Machine.seekNext
    rw [F.local?_locals]
    split
    · next v rest hv =>
      rw [hF.visit hv]
      simp only [Option.map_some, F.setLocal_locals]
      have ht := test_alike (E := E) (L := setLocal (setLocal L r rest) x v) hs hF c hR
      revert ht
      generalize K.test E (setLocal (setLocal L r rest) x v) c σ = a, Machine.test (F.env E) (F.locals (setLocal (setLocal L r rest) x v)) c τ = b
      intro ht
      cases ht with
      | fail => exact .fail
      | ok hR =>
        rename_i b _ _
        cases b with
        | true => exact Alike.ok (a := (Sought.found, setLocal (setLocal L r rest) x v)) hR
        | false => exact seekNext_alike hs hF c x r most _ hR
    · next hv => rw [hF.visit hv]; exact Alike.ok (a := (Sought.nothing, L)) hR
    · exact .fail

theorem nextFound_goes (hh : HR k k' h h') (skip : Nat) {x y : Res M (Sought × Locals M)}
    (hx : Alike F R (fun q : Sought × Locals M => (q.1, F.locals q.2)) x y) :
    Goes to F R HR (nextFound alg pc L dst fs cx ag h k p skip x) (nextFound alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p skip y) := by
  cases hx with
  | fail => exact stop_goes
  | ok hR =>
    rename_i q _ _
    obtain ⟨s, L'⟩ := q
    cases s <;> exact next_goes ⟨rfl, rfl, rfl, hR, hh⟩

theorem firstFound_goes (hh : HR k k' h h') (skip : Nat) {x y : Res M (Bool × Locals M)}
    (hx : Alike F R (fun q : Bool × Locals M => (q.1, F.locals q.2)) x y) :
    Goes to F R HR (firstFound alg pc L dst fs cx ag h k p skip x) (firstFound alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p skip y) := by
  cases hx with
  | fail => exact stop_goes
  | ok hR =>
    rename_i q _ _
    obtain ⟨s, L'⟩ := q
    cases s <;> exact next_goes ⟨rfl, rfl, rfl, hR, hh⟩

/-! ### Searches -/

theorem integers_map (down : Bool) : ∀ (n : Nat) (a : Int), (Val.integers down a n : List (Value M)).map F.val = Val.integers down a n
  | 0, _ => rfl
  | n + 1, a => congrArg (_ :: ·) (integers_map down n _)

theorem allElements_alike {x y : Res M (Value M)} (hx : Alike F R F.val x y) : Alike F R (List.map F.val) (allElements x) (allElements y) := by
  cases hx with
  | fail => exact .fail
  | @ok v σ τ hR => cases v with
    | rest vs => simp only [Filling.val, allElements, F.vals_eq]; exact .ok hR
    | interval a n d =>
      simp only [Filling.val, allElements]
      split
      · have := Alike.ok (F := F) (to := List.map F.val) (a := (Val.integers d a n : List (Value M))) hR
        rwa [integers_map] at this
      · exact .fail
    | _ => exact .fail

section
variable (hs : Fills M F R) (hF : F.Knows K)
include hs hF

theorem seek_alike (c : Test) (x : Nat) (wanted : Bool) : ∀ (vs : List (Value M)) (L : Locals M) {σ τ : M.Store}, R σ τ →
    Alike F R (Option.map F.val) (K.seek E c x wanted vs L σ) (Machine.seek (F.env E) c x wanted (vs.map F.val) (F.locals L) τ)
  | [], _, _, _, hR => Alike.ok (a := none) hR
  | v :: vs, L, σ, τ, hR => by
    simp only [List.map_cons, Knowledge.seek, Machine.seek, F.setLocal_locals]
    have ht := test_alike (E := E) (L := setLocal L x v) hs hF c hR
    revert ht
    generalize K.test E (setLocal L x v) c σ = a, Machine.test (F.env E) (F.locals (setLocal L x v)) c τ = b
    intro ht
    cases ht with
    | fail => exact .fail
    | ok hR =>
      rename_i b _ _
      cases b <;> cases wanted <;> first
        | exact Alike.ok (a := some v) hR
        | exact seek_alike c x _ vs _ hR

theorem seekOne_alike (c : Test) (x : Nat) : ∀ (vs : List (Value M)) (found : Option (Value M)) (L : Locals M) {σ τ : M.Store}, R σ τ →
    Alike F R (Option.map F.val) (K.seekOne E c x vs found L σ) (Machine.seekOne (F.env E) c x (vs.map F.val) (found.map F.val) (F.locals L) τ)
  | [], found, _, _, _, hR => Alike.ok (a := found) hR
  | v :: vs, found, L, σ, τ, hR => by
    simp only [List.map_cons, Knowledge.seekOne, Machine.seekOne, F.setLocal_locals]
    have ht := test_alike (E := E) (L := setLocal L x v) hs hF c hR
    revert ht
    generalize K.test E (setLocal L x v) c σ = a, Machine.test (F.env E) (F.locals (setLocal L x v)) c τ = b
    intro ht
    cases ht with
    | fail => exact .fail
    | ok hR =>
      rename_i b _ _
      cases b with
      | true => cases found with
        | none => exact seekOne_alike c x vs (some v) _ hR
        | some w => exact Alike.ok (a := none) hR
      | false => exact seekOne_alike c x vs found _ hR

theorem seekFirst_alike (c : Test) (x : Nat) : ∀ (vs : List (Value M)) (L : Locals M) {σ τ : M.Store}, R σ τ →
    Alike F R (fun q : Bool × Locals M => (q.1, F.locals q.2)) (K.seekFirst E c x vs L σ) (Machine.seekFirst (F.env E) c x (vs.map F.val) (F.locals L) τ)
  | [], L, _, _, hR => Alike.ok (a := (false, L)) hR
  | v :: vs, L, σ, τ, hR => by
    simp only [List.map_cons, Knowledge.seekFirst, Machine.seekFirst, F.setLocal_locals]
    have ht := test_alike (E := E) (L := setLocal L x v) hs hF c hR
    revert ht
    generalize K.test E (setLocal L x v) c σ = a, Machine.test (F.env E) (F.locals (setLocal L x v)) c τ = b
    intro ht
    cases ht with
    | fail => exact .fail
    | ok hR =>
      rename_i b _ _
      cases b with
      | true => exact Alike.ok (a := (true, setLocal L x v)) hR
      | false => exact seekFirst_alike c x vs _ hR

theorem lookFor_alike (what : Search) (x : Nat) (xs : Exp) (c : Test) (L : Locals M) (hR : R σ τ) :
    Alike F R (Option.map F.val) (K.lookFor E L what x xs c σ) (Machine.lookFor (F.env E) (F.locals L) what x xs c τ) := by
  have he := allElements_alike (eval_alike (K := K) (E := E) (L := L) hs hF (.elements xs) hR)
  unfold Knowledge.lookFor Machine.lookFor Machine.find
  revert he
  generalize allElements (K.eval E L (.elements xs) σ) = a, allElements (Machine.eval (F.env E) (F.locals L) (.elements xs) τ) = b
  intro he
  cases he with
  | fail => exact .fail
  | ok hR =>
    cases what with
    | any => exact seek_alike hs hF c x true _ L hR
    | the => exact seek_alike hs hF c x true _ L hR
    | all => exact seek_alike hs hF c x false _ L hR
    | one => exact seekOne_alike hs hF c x _ none L hR

theorem lookForFirst_alike (x rest : Nat) (xs : Exp) (c : Test) (L : Locals M) (hR : R σ τ) :
    Alike F R (fun q : Bool × Locals M => (q.1, F.locals q.2)) (K.lookForFirst E L x rest xs c σ) (Machine.lookForFirst (F.env E) (F.locals L) x rest xs c τ) := by
  have he := eval_alike (K := K) (E := E) (L := L) hs hF (.elements xs) hR
  unfold Knowledge.lookForFirst Machine.lookForFirst goToFirst
  revert he
  generalize K.eval E L (.elements xs) σ = a, Machine.eval (F.env E) (F.locals L) (.elements xs) τ = b
  intro he
  have left {vs : List (Value M)} {l : Value M} {σ τ : M.Store} (hR : R σ τ) :
      Alike F R (fun q : Bool × Locals M => (q.1, F.locals q.2)) (withLeft rest l (K.seekFirst E c x vs L σ))
        (withLeft rest (F.val l) (Machine.seekFirst (F.env E) c x (vs.map F.val) (F.locals L) τ)) := by
    have hf := seekFirst_alike (E := E) hs hF c x vs L hR
    revert hf
    generalize K.seekFirst E c x vs L σ = a, Machine.seekFirst (F.env E) c x (vs.map F.val) (F.locals L) τ = b
    intro hf
    cases hf with
    | fail => exact .fail
    | ok hR =>
      rename_i q _ _
      have := Alike.ok (F := F) (to := fun q : Bool × Locals M => (q.1, F.locals q.2)) (a := (q.1, setLocal q.2 rest l)) hR
      simp only [← F.setLocal_locals] at this
      exact this
  cases he with
  | fail => exact .fail
  | @ok v σ τ hR => cases v with
    | rest vs =>
      show Alike F R _ (withLeft rest (.rest []) (K.seekFirst E c x vs L σ)) (withLeft rest (.rest []) (Machine.seekFirst (F.env E) c x (F.vals vs) (F.locals L) τ))
      rw [F.vals_eq]; exact left (l := .rest []) hR
    | interval a n d =>
      have := left (vs := Val.integers d a n) (l := .interval (match d with | true => a - n | false => a + n) 0 d) hR
      rw [integers_map] at this
      exact this
    | _ => exact .fail

end

/-! ### Calls -/

theorem searched_goes (hh : HR k k' h h') (what : Search) (d x : Nat) {a : Res M (Option (Value M))} {b : Res M (Option (Value M))} (hx : Alike F R (Option.map F.val) a b) :
    Goes to F R HR (searched alg pc L dst fs cx ag h k p what d x a) (searched alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p what d x b) := by
  cases hx with
  | fail => exact stop_goes
  | ok hR =>
    rename_i found _ _
    have ha : what.answer (found.map F.val) = (what.answer found).map F.val := by cases what <;> cases found <;> rfl
    have hl : setFound (F.locals L) x (found.map F.val) = F.locals (setFound L x found) := by
      cases found with
      | none => rfl
      | some v => exact F.setLocal_locals L x v
    simp only [searched, ha, hl]
    cases what.answer found with
    | none => exact stop_goes
    | some v => exact goOnWith_goes alg pc (setFound L x found) dst fs cx ag k k' hR hh d v

theorem callError_alike (hs : Fills M F R) (hF : F.Knows K) (hR : R σ τ) (which : Name) :
    Alike F R F.val (callError E which alg σ) (callError (F.env E) which alg τ) := by
  unfold callError
  cases M.limits.error? which alg with
  | none => exact .fail
  | some e => exact newError_alike hs hF hR e

theorem refused_goes (hh : HR k k' h h') (which : Name) (d : Nat) {x y : Res M (Value M)} (hx : Alike F R F.val x y) :
    Goes to F R HR (refused alg pc L dst fs cx ag h k p which d x) (refused alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p which d y) := by
  cases hx with
  | fail => exact stop_goes
  | ok hR => exact goOnWith_goes alg pc L dst fs cx ag k k' hR hh d (thrownAt which _)

theorem answered_goes (hs : Fills M F R) {P : Machine.Program} (d : Nat) (σ₀ τ₀ : M.Store) (h₀ : H.State) (h₀' : H'.State) {x : HostAnswer M H.State H.Choice}
    {y : HostAnswer M H'.State H'.Choice} (hx : AnswersAlike (to h₀ h₀') F R (HR k k') x y) :
    Goes to F R HR (answered alg pc L dst fs cx ag k p P d σ₀ h₀ x)
      (answered alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) k' p P d τ₀ h₀' y) := by
  cases hx with
  | value hR hh => exact goOnWith_goes alg pc L dst fs cx ag k k' hR hh d _
  | @call a args σ τ s t hR hh =>
    simp only [answered]
    cases P.def? a with
    | none => exact stop_goes
    | some df => cases df with
      | host => exact stop_goes
      | proc q => exact started_goes alg pc L dst fs cx ag k k' p hh q d (bindArgs_alike hs false q.params args hR)
  | stop => exact stop_goes
  | @choose f g hc =>
    refine .mk (fun _ h => by cases h) (fun c q h => ?_) (fun _ _ h => by cases h)
    simp only [answered, StepResult.needs.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨_, _, rfl, fun ch x hx => ?_⟩
    rcases hc ch x hx with ⟨h₁, h₂⟩ | ⟨v, σ, τ, s, t, h₁, h₂, hR, hh⟩
    · exact .inl ⟨by simp only [h₁], by simp only [h₂]⟩
    · refine .inr ⟨⟨.alg alg (pc + 1) (setLocal L d v) dst :: fs, cx, ag, σ, s, k⟩,
        ⟨.alg alg (pc + 1) (setLocal (F.locals L) d (F.val v)) dst :: fs.map F.frame, cx.map F.addr, F.addr ag, τ, t, k'⟩,
        by simp only [h₁], by simp only [h₂], ?_⟩
      exact ⟨by simp only [List.map_cons, Filling.frame, F.setLocal_locals], rfl, rfl, hR, hh⟩

theorem enter_goes (hs : Fills M F R) {P : Machine.Program} (hH : HostGoes H H' to F R HR) (hk : Lasts HR) (hR : R σ τ) (hh : HR k k' h h') (d : Nat) (σ₀ τ₀ : M.Store)
    (t : Target M) : Goes to F R HR (Knowledge.enter alg pc L dst fs cx ag (k + 1) p P H h d σ₀ σ t)
      (Machine.enter alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) (k' + 1) p P H' h' d τ₀ τ (.ok (F.target t))) := by
  simp only [Knowledge.enter, Machine.enter, Filling.target]
  split
  · next q hq =>
    split
    · next hn =>
      have ha := bindArgs_alike hs t.lenient q.params t.args hR
      simp only [hq]
      have plain (x : Res M (List (Value M))) : Machine.asked alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' (k' + 1) p P q d x =
          started alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' (k' + 1) p q d x := by
        cases x with
        | ok vs σ => simp only [Machine.asked, Proc.known, hn]
        | fail => rfl
      rw [plain]
      exact started_goes alg pc L dst fs cx ag (k + 1) (k' + 1) p (hk 0 hh) q d ha
    · exact stop_goes
  · next hq =>
    simp only [hq]
    exact answered_goes alg pc L dst fs cx ag (k + 1) (k' + 1) p hs d σ₀ τ₀ h h' (hH k k' hR hh)
  · exact stop_goes

theorem callWith_goes (hs : Fills M F R) (hF : F.Knows K) (hH : HostGoes H H' to F R HR) (hk : Lasts HR) (hh : HR k k' h h') (d : Nat) (f : Callee) (σ₀ τ₀ : M.Store)
    {x y : Res M (List (Value M))} (hx : Alike F R (List.map F.val) x y) :
    Goes to F R HR (Knowledge.callWith alg pc L dst fs cx ag (k + 1) p E H h d f σ₀ x)
      (Machine.callWith alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) (k' + 1) p (F.env E) H' h' d f τ₀ y) := by
  cases hx with
  | fail => exact stop_goes
  | ok hR =>
    rename_i vs σ τ
    simp only [Knowledge.callWith, Machine.callWith, tooMuch_eq hs hF hR]
    cases tooMuch σ cx f vs with
    | some which => exact refused_goes alg pc L dst fs cx ag (k + 1) (k' + 1) p (hk 0 hh) which d (callError_alike alg hs hF hR which)
    | none =>
      simp only
      split
      · next t ht =>
        rw [resolve_sound hs hF hR ht]
        exact enter_goes alg pc L dst fs cx ag k k' p hs hH hk hR hh d σ₀ τ₀ t
      · exact stop_goes

/-! ### All of them -/

theorem exec_goes (hs : Fills M F R) (hF : F.Knows K) (hH : HostGoes H H' to F R HR) (hk : Lasts HR) (hR : R σ τ) (h₀ : HR k k' h h') (i : Instr) :
    Goes to F R HR (K.exec alg pc L dst fs cx ag (k + 1) p H h E σ i)
      (Machine.exec alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) (k' + 1) p H' h' (F.env E) τ i) := by
  have hh := hk 0 h₀
  cases i with
  | eval d e => exact putIn_goes alg pc L dst fs cx ag (k + 1) (k' + 1) p hh d (eval_alike hs hF e hR)
  | ret e => exact returned_goes alg pc L dst fs cx ag (k + 1) (k' + 1) p hh (eval_alike hs hF e hR)
  | returnIfAbrupt d e => exact unwrapped_goes alg pc L dst fs cx ag (k + 1) (k' + 1) p hh d (eval_alike hs hF e hR)
  | mustBeNormal d e => exact normalOnly_goes alg pc L dst fs cx ag (k + 1) (k' + 1) p hh d (eval_alike hs hF e hR)
  | setField r f e => exact putInField_goes alg pc L dst fs cx ag (k + 1) (k' + 1) p hs hh f (evalAll_alike hs hF _ hR)
  | setElem l i e => exact putInList_goes alg pc L dst fs cx ag (k + 1) (k' + 1) p hs hF hh (evalAll_alike hs hF _ hR)
  | act a args => exact actOn_goes alg pc L dst fs cx ag (k + 1) (k' + 1) p hs hF hh (evalArgs_alike hs hF args hR)
  | call d f args => exact callWith_goes alg pc L dst fs cx ag k k' p hs hF hH hk h₀ d f σ τ (evalArgs_alike hs hF args hR)
  | jump skip => exact next_goes ⟨rfl, rfl, rfl, hR, hh⟩
  | loop back => exact next_goes ⟨rfl, rfl, rfl, hR, hh⟩
  | next x r skip =>
    simp only [Knowledge.exec, Machine.exec, F.local?_locals]
    exact nextOf_goes alg pc L dst fs cx ag (k + 1) (k' + 1) p hF hR hh x r skip _
  | nextSuch x r c skip => exact nextFound_goes alg pc L dst fs cx ag (k + 1) (k' + 1) p hh skip (seekNext_alike hs hF c x r _ L hR)
  | first x r xs c skip => exact firstFound_goes alg pc L dst fs cx ag (k + 1) (k' + 1) p hh skip (lookForFirst_alike hs hF x r xs c L hR)
  | search what d x xs c => exact searched_goes alg pc L dst fs cx ag (k + 1) (k' + 1) p hh what d x (lookFor_alike hs hF what x xs c L hR)
  | branch t skip => exact branchOn_goes alg pc L dst fs cx ag (k + 1) (k' + 1) p hh skip (test_alike hs hF t hR)
  | assert t => exact assertThat_goes alg pc L dst fs cx ag (k + 1) (k' + 1) p hh (test_alike hs hF t hR)
  | resume => exact stop_goes
  | suspend => exact stop_goes
  | unsupported => exact stop_goes

end

/-! ## The step of the machine -/

section
variable {H H' : HostOps M} {to : H.State → H'.State → H'.Choice → H.Choice → Prop} {HR : Nat → Nat → H.State → H'.State → Prop}

/-- A stop is no going on, so what a program sees of a limit changes nothing here. -/
theorem Goes.seen {P : Machine.Program} {n : Nat} {x : StepResult M H} {y : StepResult M H'} (hg : Goes to F R HR x y) : Goes to F R HR x (seenByProgram P n y) where
  next c hc := by obtain ⟨d, rfl, hu⟩ := hg.next c hc; exact ⟨d, rfl, hu⟩
  needs c f hc := by obtain ⟨d, g, rfl, hu⟩ := hg.needs c f hc; exact ⟨d, g, rfl, hu⟩
  done v c hc := by obtain ⟨d, rfl, hu⟩ := hg.done v c hc; exact ⟨d, rfl, hu⟩

/-- spec 025 FR2: where a step with unknowns goes on, ends or asks, the machine does so alike from every configuration that has values in their place, wherever its
cells are. -/
theorem step_goes (P : Machine.Program) (hs : Fills M F R) (hF : F.Knows K) (hH : HostGoes H H' to F R HR) (hk : Lasts HR) {c : Config M H} {d : Config M H'}
    (hu : Under F R HR c d) : Goes to F R HR (K.step P H c) (Machine.step P H' d) := by
  obtain ⟨fs, cx, ag, σ, h, k⟩ := c
  obtain ⟨gs, dx, bg, τ, h', k'⟩ := d
  obtain ⟨hf, hc, ha, hR, hh⟩ := hu
  simp only at hf hc ha hR hh
  subst hf hc ha
  rcases fs with _ | ⟨f, fs⟩
  · exact stop_goes
  · cases f with
    | resumed => exact stop_goes
    | alg alg pc L dst =>
      simp only [Knowledge.step]
      show Goes to F R HR _ (runLine P H' alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) τ h' k' (fetch P alg pc))
      split
      · next p i hl => rw [hl]; exact (exec_goes alg pc L dst fs cx ag k k' p hs hF hH hk hR hh i).seen
      · exact stop_goes

end

end Facts
