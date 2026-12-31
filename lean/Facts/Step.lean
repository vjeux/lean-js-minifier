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

/-- When `x` goes on, ends or asks for a choice, `y` does so alike. For each choice of the real host, `to` says which one of the other host stands for it. -/
structure Goes {H H' : HostOps M} (to : H'.Choice → H.Choice) (F : Filling M.toSorts) (R : M.Store → M.Store → Prop) (HR : Nat → Nat → H.State → H'.State → Prop)
    (x : StepResult M H) (y : StepResult M H') : Prop where
  next : ∀ c, x = .next c → ∃ d, y = .next d ∧ Under F R HR c d
  needs : ∀ c f, x = .needs c f → ∃ d g, y = .needs d g ∧
    ∀ ch, (f (to ch) = none ∧ g ch = none) ∨ ∃ c' d', f (to ch) = some c' ∧ g ch = some d' ∧ Under F R HR c' d'
  done : ∀ v c, x = .done v c → ∃ d, y = .done (F.val v) d ∧ Under F R HR c d

/-- What an operation of the one host answers, and what that of the real one does. -/
inductive AnswersAlike {State State' Choice Choice' : Type} (to : Choice' → Choice) (F : Filling M.toSorts) (R : M.Store → M.Store → Prop) (HR : State → State' → Prop) :
    HostAnswer M State Choice → HostAnswer M State' Choice' → Prop where
  | value {v : Value M} {σ τ : M.Store} {s : State} {t : State'} (hR : R σ τ) (hh : HR s t) : AnswersAlike to F R HR (.value v σ s) (.value (F.val v) τ t)
  | call {a : AlgId} {args : List (Value M)} {σ τ : M.Store} {s : State} {t : State'} (hR : R σ τ) (hh : HR s t) :
      AnswersAlike to F R HR (.call a args σ s) (.call a (args.map F.val) τ t)
  | choose {f : Choice → Option (Value M × M.Store × State)} {g : Choice' → Option (Value M × M.Store × State')}
      (h : ∀ ch, (f (to ch) = none ∧ g ch = none) ∨ ∃ v σ τ s t, f (to ch) = some (v, σ, s) ∧ g ch = some (F.val v, τ, t) ∧ R σ τ ∧ HR s t) :
      AnswersAlike to F R HR (.choose f) (.choose g)
  | stop {why : Stop} {y : HostAnswer M State' Choice'} : AnswersAlike to F R HR (.stop why) y

/-- The operations of the one host do what those of the real one do. They are asked at the next step of each run. -/
def HostGoes (H H' : HostOps M) (to : H'.Choice → H.Choice) (F : Filling M.toSorts) (R : M.Store → M.Store → Prop) (HR : Nat → Nat → H.State → H'.State → Prop) : Prop :=
  ∀ {a : AlgId} {args : List (Value M)} {σ τ : M.Store} {s : H.State} {t : H'.State} (k k' : Nat), R σ τ → HR k k' s t →
    AnswersAlike to F R (HR (k + 1) (k' + 1)) (H.op a args (k + 1) σ s) (H'.op a (args.map F.val) (k' + 1) τ t)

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
  | .ok vs σ => match K.acts a vs with
    | true => acted alg pc L dst fs cx ag h k p (Act.run a E vs σ cx)
    | false => refuse alg pc L dst fs cx ag h k σ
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
variable {H H' : HostOps M} {to : H'.Choice → H.Choice} {HR : Nat → Nat → H.State → H'.State → Prop} {h : H.State} {h' : H'.State}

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
  rw [hF.visit]
  rcases v.visit with _ | _ | ⟨v, rest⟩
  · exact stop_goes
  · exact next_goes ⟨rfl, rfl, rfl, hR, hh⟩
  · simp only [Option.map_some, F.setLocal_locals]
    exact goOnWith_goes alg pc (setLocal L r rest) dst fs cx ag k k' hR hh x v

end

end Facts
