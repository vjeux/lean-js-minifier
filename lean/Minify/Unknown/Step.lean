import Minify.Unknown.Actions

/-!
# The step, under other addresses

From two configurations that differ in addresses alone, the machine takes the same step (spec 020 FR2). It is proved for the instructions that
`allowed` says yes to: their expressions, conditions and actions have a proof, and the operation of the host that they call, if they call one, is
among those of `ok`. `goesOn` takes one such step.
-/

namespace Minify

open Ecma Ecma.Machine Ecma.Notation

variable {M : Model} {F : Filling M.toSorts} {R : M.Store → M.Store → Prop} {σ τ : M.Store} {E : Env M}

/-- Two configurations that differ in addresses alone. `HR` says what the states of the host have to do with each other, after how many steps of each run:
no program can read these numbers, but the host writes them beside what it logs. -/
structure Under {H : HostOps M} (F : Filling M.toSorts) (R : M.Store → M.Store → Prop) (HR : Nat → Nat → H.State → H.State → Prop) (c d : Config M H) : Prop where
  frames : d.frames = c.frames.map F.frame
  context : d.context = c.context.map F.addr
  agent : d.agent = F.addr c.agent
  store : R c.store d.store
  host : HR c.steps d.steps c.host d.host

/-- When `x` goes on, `y` does, to a configuration that differs in addresses alone. When `x` asks for a choice, `y` does, and with each choice either both
go on in this way or neither does. -/
structure Goes {H : HostOps M} (F : Filling M.toSorts) (R : M.Store → M.Store → Prop) (HR : Nat → Nat → H.State → H.State → Prop) (x y : StepResult M H) : Prop where
  next : ∀ c, x = .next c → ∃ d, y = .next d ∧ Under F R HR c d
  needs : ∀ c f, x = .needs c f → ∃ d g, y = .needs d g ∧ ∀ ch, (f ch = none ∧ g ch = none) ∨ ∃ c' d', f ch = some c' ∧ g ch = some d' ∧ Under F R HR c' d'

/-- What an operation of the host answers, `x` and under other addresses `y`. -/
inductive AnswersAlike {State Choice : Type} (F : Filling M.toSorts) (R : M.Store → M.Store → Prop) (HR : State → State → Prop) :
    HostAnswer M State Choice → HostAnswer M State Choice → Prop where
  | value {v : Value M} {σ τ : M.Store} {s t : State} (hR : R σ τ) (hh : HR s t) : AnswersAlike F R HR (.value v σ s) (.value (F.val v) τ t)
  | choose {f g : Choice → Option (Value M × M.Store × State)}
      (h : ∀ ch, (f ch = none ∧ g ch = none) ∨ ∃ v σ τ s t, f ch = some (v, σ, s) ∧ g ch = some (F.val v, τ, t) ∧ R σ τ ∧ HR s t) :
      AnswersAlike F R HR (.choose f) (.choose g)
  | stop {why : Stop} {y : HostAnswer M State Choice} : AnswersAlike F R HR (.stop why) y

/-- The operations of the host that `ok` allows do the same under other addresses. They are asked at the next step of each run. -/
def HostGoes (H : HostOps M) (F : Filling M.toSorts) (R : M.Store → M.Store → Prop) (HR : Nat → Nat → H.State → H.State → Prop)
    (ok : AlgId → List (Value M) → Bool) : Prop :=
  ∀ {a : AlgId} {args : List (Value M)} {σ τ : M.Store} {s t : H.State} (k k' : Nat), ok a args = true → R σ τ → HR k k' s t →
    AnswersAlike F R (HR (k + 1) (k' + 1)) (H.op a args (k + 1) σ s) (H.op a (args.map F.val) (k' + 1) τ t)

section
variable {H : HostOps M} {HR : Nat → Nat → H.State → H.State → Prop} {h h' : H.State}

theorem next_goes {c d : Config M H} (hu : Under F R HR c d) : Goes F R HR (.next c) (.next d) where
  next _ hc := by cases hc; exact ⟨d, rfl, hu⟩
  needs _ _ hc := by cases hc

theorem stop_goes {why : Stop} {c : Config M H} {y : StepResult M H} : Goes F R HR (.stop why c) y := .mk (fun _ hc => by cases hc) (fun _ _ hc => by cases hc)

theorem done_goes {v : Value M} {c : Config M H} {y : StepResult M H} : Goes F R HR (.done v c) y := .mk (fun _ hc => by cases hc) (fun _ _ hc => by cases hc)

variable (alg : AlgId) (pc : Nat) (L : Locals M) (dst : Nat) (fs : List (Frame M.toSorts)) (cx : List Ref) (ag : Ref) (k k' : Nat) (p : StepPath)

theorem goOn_goes (hR : R σ τ) (hh : HR k k' h h') :
    Goes F R HR (goOn alg pc L dst fs ag h k cx σ) (goOn alg pc (F.locals L) dst (fs.map F.frame) (F.addr ag) h' k' (cx.map F.addr) τ) :=
  next_goes ⟨rfl, rfl, rfl, hR, hh⟩

theorem goOnWith_goes (hR : R σ τ) (hh : HR k k' h h') (d : Nat) (v : Value M) :
    Goes F R HR (goOnWith alg pc L dst fs cx ag h k d v σ)
      (goOnWith alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' d (F.val v) τ) :=
  next_goes ⟨by simp only [List.map_cons, Filling.frame, F.setLocal_locals], rfl, rfl, hR, hh⟩

theorem returnValue_goes (hR : R σ τ) (hh : HR k k' h h') (v : Value M) :
    Goes F R HR (returnValue dst fs cx ag h k v σ) (returnValue dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' (F.val v) τ) := by
  unfold returnValue
  rw [deliver_eq]
  cases deliver fs dst v with
  | none => exact done_goes
  | some fs => exact next_goes ⟨rfl, rfl, rfl, hR, hh⟩

theorem putIn_goes (hh : HR k k' h h') (d : Nat) {x y : Res M (Value M)} (hx : Alike F R F.val x y) :
    Goes F R HR (putIn alg pc L dst fs cx ag h k p d x) (putIn alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p d y) := by
  cases hx with
  | ok hR => exact goOnWith_goes alg pc L dst fs cx ag k k' hR hh d _
  | fail hR => exact stop_goes
  | unknown => exact stop_goes

theorem putInField_goes (hs : Fills M F R) (hF : F.Pure) (hh : HR k k' h h') (f : Name) {x y : Res M (List (Value M))} (hx : Alike F R (List.map F.val) x y) :
    Goes F R HR (putInField alg pc L dst fs cx ag h k p f x) (putInField alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p f y) := by
  cases hx with
  | fail hR => exact stop_goes
  | unknown => exact stop_goes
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

theorem putInList_goes (hs : Fills M F R) (hF : F.Pure) (hh : HR k k' h h') {x y : Res M (List (Value M))} (hx : Alike F R (List.map F.val) x y) :
    Goes F R HR (putInList alg pc L dst fs cx ag h k p x) (putInList alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p y) := by
  cases hx with
  | fail hR => exact stop_goes
  | unknown => exact stop_goes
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

theorem actOn_goes (hs : Fills M F R) (hF : F.Pure) (hh : HR k k' h h') {a : Action} (ha : acts a = true) {x y : Res M (List (Value M))}
    (hx : Alike F R (List.map F.val) x y) :
    Goes F R HR (actOn alg pc L dst fs cx ag h k p a E x) (actOn alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p a (F.env E) y) := by
  cases hx with
  | fail hR => exact stop_goes
  | unknown => exact stop_goes
  | @ok vs σ τ hR =>
    have := act_alike ha hs hF (E := E) hR vs cx
    unfold actOn
    simp only
    revert this
    generalize Act.run a E vs σ cx = x, Act.run a (F.env E) (vs.map F.val) τ (cx.map F.addr) = y
    intro this
    cases this with
    | ok hR => exact goOn_goes alg pc L dst fs _ ag k k' hR hh
    | fail hR => exact stop_goes
    | unknown => exact stop_goes

theorem started_goes (hh : HR k k' h h') (q : Proc) (d : Nat) {x y : Res M (List (Value M))} (hx : Alike F R (List.map F.val) x y) :
    Goes F R HR (started alg pc L dst fs cx ag h k p q d x) (started alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p q d y) := by
  cases hx with
  | fail hR => exact stop_goes
  | unknown => exact stop_goes
  | ok hR => exact next_goes ⟨by simp only [List.map_cons, Filling.frame, initialLocals_eq], rfl, rfl, hR, hh⟩

theorem returned_goes (hh : HR k k' h h') {x y : Res M (Value M)} (hx : Alike F R F.val x y) :
    Goes F R HR (returned alg pc L dst fs cx ag h k p x) (returned alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p y) := by
  cases hx with
  | fail hR => exact stop_goes
  | unknown => exact stop_goes
  | ok hR => exact returnValue_goes dst fs cx ag k k' hR hh _

theorem unwrapped_goes (hh : HR k k' h h') (d : Nat) {x y : Res M (Value M)} (hx : Alike F R F.val x y) :
    Goes F R HR (unwrapped alg pc L dst fs cx ag h k p d x) (unwrapped alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p d y) := by
  cases hx with
  | fail hR => exact stop_goes
  | unknown => exact stop_goes
  | @ok v σ τ hR => cases v with
    | completion t v w =>
      simp only [Filling.val, unwrapped]
      cases Nat.beq t n%"normal" with
      | true => exact goOnWith_goes alg pc L dst fs cx ag k k' hR hh d v
      | false => exact returnValue_goes dst fs cx ag k k' hR hh (.completion t v w)
    | _ => exact stop_goes

theorem normalOnly_goes (hh : HR k k' h h') (d : Nat) {x y : Res M (Value M)} (hx : Alike F R F.val x y) :
    Goes F R HR (normalOnly alg pc L dst fs cx ag h k p d x) (normalOnly alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p d y) := by
  cases hx with
  | fail hR => exact stop_goes
  | unknown => exact stop_goes
  | @ok v σ τ hR => cases v with
    | completion t v w =>
      simp only [Filling.val, normalOnly]
      cases Nat.beq t n%"normal" with
      | true => exact goOnWith_goes alg pc L dst fs cx ag k k' hR hh d v
      | false => cases limitOf t w <;> exact stop_goes
    | _ => exact stop_goes

theorem branchOn_goes (hh : HR k k' h h') (skip : Nat) {x y : Res M Bool} (hx : Alike F R id x y) :
    Goes F R HR (branchOn alg pc L dst fs cx ag h k p skip x) (branchOn alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p skip y) := by
  cases hx with
  | fail hR => exact stop_goes
  | unknown => exact stop_goes
  | ok hR =>
    rename_i b _ _
    cases b with
    | true => exact goOn_goes alg pc L dst fs cx ag k k' hR hh
    | false => exact next_goes ⟨rfl, rfl, rfl, hR, hh⟩

theorem assertThat_goes (hh : HR k k' h h') {x y : Res M Bool} (hx : Alike F R id x y) :
    Goes F R HR (assertThat alg pc L dst fs cx ag h k p x) (assertThat alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p y) := by
  cases hx with
  | fail hR => exact stop_goes
  | unknown => exact stop_goes
  | ok hR =>
    rename_i b _ _
    cases b with
    | true => exact goOn_goes alg pc L dst fs cx ag k k' hR hh
    | false => exact stop_goes

theorem nextOf_goes (hF : F.Pure) (hR : R σ τ) (hh : HR k k' h h') (x r skip : Nat) (v : Value M) :
    Goes F R HR (nextOf alg pc L dst fs cx ag h k p x r skip σ v)
      (nextOf alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p x r skip τ (F.val v)) := by
  unfold nextOf
  rw [hF.visit]
  rcases v.visit with _ | _ | ⟨v, rest⟩
  · exact stop_goes
  · exact next_goes ⟨rfl, rfl, rfl, hR, hh⟩
  · simp only [Option.map_some, F.setLocal_locals]
    exact goOnWith_goes alg pc (setLocal L r rest) dst fs cx ag k k' hR hh x v

theorem seekNext_alike (hs : Fills M F R) (hF : F.Pure) {c : Test} (hc : coveredTest M c = true) (x r : Nat) : ∀ (most : Nat) (L : Locals M) {σ τ : M.Store}, R σ τ →
    Alike F R (fun q : Sought × Locals M => (q.1, F.locals q.2)) (seekNext E c x r most L σ) (seekNext (F.env E) c x r most (F.locals L) τ)
  | 0, L, _, _, hR => Alike.ok (a := (Sought.more, L)) hR
  | most + 1, L, σ, τ, hR => by
    unfold seekNext
    rw [F.local?_locals, hF.visit]
    rcases (local? L r).visit with _ | _ | ⟨v, rest⟩
    · exact .fail hR
    · exact Alike.ok (a := (Sought.nothing, L)) hR
    · simp only [Option.map_some, F.setLocal_locals]
      have ht := test_alike (E := E) (L := setLocal (setLocal L r rest) x v) hs hF c hc hR
      revert ht
      generalize test E (setLocal (setLocal L r rest) x v) c σ = a, test (F.env E) (F.locals (setLocal (setLocal L r rest) x v)) c τ = b
      intro ht
      cases ht with
      | fail hR => exact .fail hR
      | unknown => exact .unknown
      | ok hR =>
        rename_i b _ _
        cases b with
        | true => exact Alike.ok (a := (Sought.found, setLocal (setLocal L r rest) x v)) hR
        | false => exact seekNext_alike hs hF hc x r most _ hR

theorem nextFound_goes (hh : HR k k' h h') (skip : Nat) {x y : Res M (Sought × Locals M)}
    (hx : Alike F R (fun q : Sought × Locals M => (q.1, F.locals q.2)) x y) :
    Goes F R HR (nextFound alg pc L dst fs cx ag h k p skip x) (nextFound alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p skip y) := by
  cases hx with
  | fail hR => exact stop_goes
  | unknown => exact stop_goes
  | ok hR =>
    rename_i q _ _
    obtain ⟨s, L'⟩ := q
    cases s <;> exact next_goes ⟨rfl, rfl, rfl, hR, hh⟩

/-! ## Calls -/

/-- No algorithm of the program has a shortcut: each call runs the steps of the text. -/
def Plain (P : Machine.Program) : Prop := ∀ a q, P.def? a = some (.proc q) → q.shortcut = none

theorem asked_goes {P : Machine.Program} {q : Proc} (hq : q.shortcut = none) (hh : HR k k' h h') (d : Nat) {x y : Res M (List (Value M))}
    (hx : Alike F R (List.map F.val) x y) :
    Goes F R HR (Machine.asked alg pc L dst fs cx ag h k p P q d x) (Machine.asked alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p P q d y) := by
  have hn := fun (cx : List Ref) (vs : List (Value M)) (σ : M.Store) => (show q.known P cx vs σ = (none, σ) by unfold Proc.known; rw [hq])
  cases hx with
  | fail hR => exact stop_goes
  | unknown => exact stop_goes
  | ok hR =>
    simp only [Machine.asked, hn]
    exact started_goes alg pc L dst fs cx ag k k' p hh q d (.ok hR)

theorem callError_alike (hs : Fills M F R) (hF : F.Pure) (hR : R σ τ) (which : Name) :
    Alike F R F.val (callError E which alg σ) (callError (F.env E) which alg τ) := by
  unfold callError
  cases M.limits.error? which alg with
  | none => exact .fail hR
  | some e => exact newError_alike hs hF hR e

theorem refused_goes (hh : HR k k' h h') (which : Name) (d : Nat) {x y : Res M (Value M)} (hx : Alike F R F.val x y) :
    Goes F R HR (refused alg pc L dst fs cx ag h k p which d x) (refused alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) h' k' p which d y) := by
  cases hx with
  | fail hR => exact stop_goes
  | unknown => exact stop_goes
  | ok hR => exact goOnWith_goes alg pc L dst fs cx ag k k' hR hh d (thrownAt which _)

/-- Whether a call to the host, if this is one, is one that `ok` allows. -/
def hostOk (P : Machine.Program) (ok : AlgId → List (Value M) → Bool) (a : AlgId) (args : List (Value M)) : Bool :=
  match P.def? a with
  | some .host => ok a args
  | _ => true

/-- The same for a call instruction whose arguments are `vs`. -/
def callOk (E : Env M) (ok : AlgId → List (Value M) → Bool) (f : Callee) : Res M (List (Value M)) → Bool
  | .ok vs σ => match resolve E σ f vs with
    | .ok t => hostOk E.prog ok t.alg t.args
    | .error _ => true
  | .fail .. => true

theorem answered_goes {P : Machine.Program} (d : Nat) (σ₀ τ₀ : M.Store) (h₀ h₀' : H.State) {x : HostAnswer M H.State H.Choice} {y : HostAnswer M H.State H.Choice}
    (hx : AnswersAlike F R (HR k k') x y) :
    Goes F R HR (answered alg pc L dst fs cx ag k p P d σ₀ h₀ x)
      (answered alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) k' p P d τ₀ h₀' y) := by
  cases hx with
  | value hR hh => exact goOnWith_goes alg pc L dst fs cx ag k k' hR hh d _
  | stop => exact stop_goes
  | @choose f g hc =>
    refine .mk (fun _ h => by cases h) (fun c q h => ?_)
    simp only [answered, StepResult.needs.injEq] at h
    obtain ⟨-, rfl⟩ := h
    refine ⟨_, _, rfl, fun ch => ?_⟩
    rcases hc ch with ⟨h₁, h₂⟩ | ⟨v, σ, τ, s, t, h₁, h₂, hR, hh⟩
    · exact .inl ⟨by simp only [h₁], by simp only [h₂]⟩
    · refine .inr ⟨⟨.alg alg (pc + 1) (setLocal L d v) dst :: fs, cx, ag, σ, s, k⟩,
        ⟨.alg alg (pc + 1) (setLocal (F.locals L) d (F.val v)) dst :: fs.map F.frame, cx.map F.addr, F.addr ag, τ, t, k'⟩,
        by simp only [h₁], by simp only [h₂], ?_⟩
      exact ⟨by simp only [List.map_cons, Filling.frame, F.setLocal_locals], rfl, rfl, hR, hh⟩

/-- The host's own relation goes on with the steps. -/
def Lasts (HR : Nat → Nat → H.State → H.State → Prop) : Prop := ∀ {k k' s t}, HR k k' s t → HR (k + 1) (k' + 1) s t

theorem callWith_goes (hs : Fills M F R) (hF : F.Pure) (hP : Plain E.prog) {ok : AlgId → List (Value M) → Bool} (hH : HostGoes H F R HR ok)
    (hk : Lasts HR) (hh : HR k k' h h') (d : Nat) (f : Callee) (σ₀ τ₀ : M.Store) {x y : Res M (List (Value M))}
    (hx : Alike F R (List.map F.val) x y) (hok : callOk E ok f x = true) :
    Goes F R HR (callWith alg pc L dst fs cx ag (k + 1) p E H h d f σ₀ x)
      (callWith alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) (k' + 1) p (F.env E) H h' d f τ₀ y) := by
  cases hx with
  | fail hR => exact stop_goes
  | unknown => exact stop_goes
  | ok hR =>
    rename_i vs σ τ
    simp only [callWith, tooMuch_eq hs hF hR]
    cases tooMuch σ cx f vs with
    | some which => exact refused_goes alg pc L dst fs cx ag (k + 1) (k' + 1) p (hk hh) which d (callError_alike alg hs hF hR which)
    | none =>
      simp only [callOk] at hok
      simp only [resolve_eq hs hF hR]
      revert hok
      cases resolve E σ f vs with
      | error e => intro _; exact stop_goes
      | ok t =>
        intro hok
        simp only [Except.map, enter, Filling.target, hostOk] at hok ⊢
        show Goes F R HR _ (match E.prog.def? t.alg with | some (.proc q) => _ | some .host => _ | none => _)
        cases hd : E.prog.def? t.alg with
        | none => exact stop_goes
        | some df => cases df with
          | proc q => exact asked_goes alg pc L dst fs cx ag (k + 1) (k' + 1) p (hP _ _ hd) (hk hh) d (bindArgs_alike hs t.lenient q.params t.args hR)
          | host =>
            rw [hd] at hok
            exact answered_goes alg pc L dst fs cx ag (k + 1) (k' + 1) p d σ₀ τ₀ h h' (hH k k' hok hR hh)

/-! ## Instructions -/

/-- The instructions with a proof, whatever the values are. -/
def coveredInstr (M : Model) : Instr → Bool
  | .eval _ e | .ret e | .returnIfAbrupt _ e | .mustBeNormal _ e => coveredExp M e
  | .setField r _ e => coveredExp M r && coveredExp M e
  | .setElem l i e => coveredExps M [l, i, e]
  | .act a args => acts a && coveredExps M args
  | .call _ _ args => coveredExps M args
  | .jump _ | .loop _ | .next _ _ _ => true
  | .branch t _ | .assert t | .nextSuch _ _ t _ => coveredTest M t
  | .first .. | .search .. | .resume .. | .suspend .. | .unsupported _ => false

/-- Whether the instruction calls only what `ok` allows of the host. -/
def instrOk (E : Env M) (L : Locals M) (σ : M.Store) (ok : AlgId → List (Value M) → Bool) : Instr → Bool
  | .call _ f args => callOk E ok f (evalArgs E L args σ)
  | _ => true

theorem exec_goes (hs : Fills M F R) (hF : F.Pure) (hP : Plain E.prog) {ok : AlgId → List (Value M) → Bool} (hH : HostGoes H F R HR ok)
    (hk : Lasts HR) (hR : R σ τ) (h₀ : HR k k' h h') (i : Instr) (hi : coveredInstr M i = true) (hok : instrOk E L σ ok i = true) :
    Goes F R HR (exec alg pc L dst fs cx ag (k + 1) p H h E σ i)
      (exec alg pc (F.locals L) dst (fs.map F.frame) (cx.map F.addr) (F.addr ag) (k' + 1) p H h' (F.env E) τ i) := by
  have hh := hk h₀
  cases i with
  | eval d e => exact putIn_goes alg pc L dst fs cx ag (k + 1) (k' + 1) p hh d (eval_alike hs hF e hi hR)
  | ret e => exact returned_goes alg pc L dst fs cx ag (k + 1) (k' + 1) p hh (eval_alike hs hF e hi hR)
  | returnIfAbrupt d e => exact unwrapped_goes alg pc L dst fs cx ag (k + 1) (k' + 1) p hh d (eval_alike hs hF e hi hR)
  | mustBeNormal d e => exact normalOnly_goes alg pc L dst fs cx ag (k + 1) (k' + 1) p hh d (eval_alike hs hF e hi hR)
  | setField r f e => exact putInField_goes alg pc L dst fs cx ag (k + 1) (k' + 1) p hs hF hh f (evalAll_alike hs hF _ (two_covered hi) hR)
  | setElem l i e => exact putInList_goes alg pc L dst fs cx ag (k + 1) (k' + 1) p hs hF hh (evalAll_alike hs hF _ hi hR)
  | act a args =>
    simp only [coveredInstr, Bool.and_eq_true] at hi
    exact actOn_goes alg pc L dst fs cx ag (k + 1) (k' + 1) p hs hF hh hi.1 (evalArgs_alike hs hF args hi.2 hR)
  | call d f args => exact callWith_goes alg pc L dst fs cx ag k k' p hs hF hP hH hk h₀ d f σ τ (evalArgs_alike hs hF args hi hR) hok
  | jump skip => exact next_goes ⟨rfl, rfl, rfl, hR, hh⟩
  | loop back => exact next_goes ⟨rfl, rfl, rfl, hR, hh⟩
  | next x r skip =>
    simp only [exec, F.local?_locals]
    exact nextOf_goes alg pc L dst fs cx ag (k + 1) (k' + 1) p hF hR hh x r skip _
  | nextSuch x r c skip => exact nextFound_goes alg pc L dst fs cx ag (k + 1) (k' + 1) p hh skip (seekNext_alike hs hF hi x r _ L hR)
  | branch t skip => exact branchOn_goes alg pc L dst fs cx ag (k + 1) (k' + 1) p hh skip (test_alike hs hF t hi hR)
  | assert t => exact assertThat_goes alg pc L dst fs cx ag (k + 1) (k' + 1) p hh (test_alike hs hF t hi hR)
  | first => cases hi
  | search => cases hi
  | resume => cases hi
  | suspend => cases hi
  | unsupported => cases hi

end

/-! ## The step -/

section
variable {H : HostOps M}

/-- Whether the next step has a proof: there is an instruction, it is one of `coveredInstr`, and of the host it calls only what `ok` allows. -/
def proven (P : Machine.Program) (ok : AlgId → List (Value M) → Bool) (c : Config M H) : Bool :=
  match c with
  | ⟨.alg alg pc L _ :: fs, cx, ag, σ, _, _⟩ => match fetch P alg pc with
    | some ⟨_, i⟩ => coveredInstr M i && instrOk ⟨P, fs, cx, ag⟩ L σ ok i
    | none => false
  | _ => false

/-- What the step gives, when no stop at a limit is turned into a throw on the way. A throw at a limit is seen by the program, and it isn't covered. -/
def plainStep (P : Machine.Program) (H : HostOps M) (c : Config M H) : StepResult M H :=
  match c with
  | ⟨.alg alg pc L dst :: fs, cx, ag, σ, h, k⟩ => match fetch P alg pc with
    | some ⟨p, i⟩ => exec alg pc L dst fs cx ag (k + 1) p H h ⟨P, fs, cx, ag⟩ σ i
    | none => .stop (.stuck alg 0 n%"no instruction") ⟨.alg alg pc L dst :: fs, cx, ag, σ, h, k⟩
  | ⟨fs, cx, ag, σ, h, k⟩ => .stop (.stuck 0 0 n%"nothing to run") ⟨fs, cx, ag, σ, h, k⟩

theorem step_next {P : Machine.Program} {c c' : Config M H} (h : plainStep P H c = .next c') : step P H c = .next c' := by
  obtain ⟨fs, cx, ag, σ, s, k⟩ := c
  rcases fs with _ | ⟨f, fs⟩
  · cases h
  · cases f with
    | resumed => cases h
    | alg alg pc L dst =>
      simp only [plainStep] at h
      show runLine P H alg pc L dst fs cx ag σ s k (fetch P alg pc) = _
      split at h
      · next p i hl => rw [hl]; show seenByProgram P (k + 1) (exec _ _ _ _ _ _ _ _ _ _ _ _ _ _) = _; rw [h]; rfl
      · cases h

theorem step_needs {P : Machine.Program} {c c' : Config M H} {f} (h : plainStep P H c = .needs c' f) : step P H c = .needs c' f := by
  obtain ⟨fs, cx, ag, σ, s, k⟩ := c
  rcases fs with _ | ⟨g, fs⟩
  · cases h
  · cases g with
    | resumed => cases h
    | alg alg pc L dst =>
      simp only [plainStep] at h
      show runLine P H alg pc L dst fs cx ag σ s k (fetch P alg pc) = _
      split at h
      · next p i hl => rw [hl]; show seenByProgram P (k + 1) (exec _ _ _ _ _ _ _ _ _ _ _ _ _ _) = _; rw [h]; rfl
      · cases h

/-- spec 020 FR2: from two configurations that differ in addresses alone the machine takes the same step, to two that do, and asks for the same choice,
where the step has a proof. -/
theorem plainStep_goes {P : Machine.Program} (hP : Plain P) {ok : AlgId → List (Value M) → Bool} {HR : Nat → Nat → H.State → H.State → Prop}
    (hs : Fills M F R) (hF : F.Pure) (hH : HostGoes H F R HR ok) (hk : Lasts HR) {c d : Config M H} (hp : proven P ok c = true) (hu : Under F R HR c d) :
    Goes F R HR (plainStep P H c) (plainStep P H d) := by
  obtain ⟨fs, cx, ag, σ, h, k⟩ := c
  obtain ⟨gs, dx, bg, τ, h', k'⟩ := d
  obtain ⟨hf, hc, ha, hR, hh⟩ := hu
  simp only at hf hc ha hR hh
  subst hf hc ha
  rcases fs with _ | ⟨f, fs⟩
  · cases hp
  · cases f with
    | resumed => cases hp
    | alg alg pc L dst =>
      simp only [proven] at hp
      split at hp
      · next p i hl =>
        rw [Bool.and_eq_true] at hp
        simp only [plainStep, List.map_cons, Filling.frame, hl]
        exact exec_goes alg pc L dst fs cx ag k k' p hs hF hP hH hk hR hh i hp.1 hp.2
      · cases hp

end

end Minify
