import Facts.Answers
import Facts.Comes
import Facts.Summary

/-!
# Following a run with unknowns from one choice to the next

`Knowledge.follow` runs a configuration in which some values are unknown until it needs a choice. Where a call has a summary, it takes that instead of the steps. Whatever
it finds is so of every configuration that has values in the place of the unknowns, wherever its cells are (spec 025 FR2, FR5). So one run on a small copy of a page's state
says what all pages in that state do.
-/

namespace Facts

open Ecma Ecma.Machine

/-! ## Steps of lean-web's rules -/

theorem comes_of_run {M : Model} {P : Machine.Program} {H : HostOps M} : ∀ {k : Nat} {c c' : Config M H}, run k P H c [] = .outOfSteps c' [] → Comes P H c c'
  | 0, _, _, h => by cases h; exact .here
  | k + 1, c, c', h => by
    unfold run at h
    split at h
    · next hs => exact .next hs (comes_of_run h)
    · cases h
    · cases h
    · cases h

theorem comes_of_goes {M : Model} {P : Machine.Program} {H : HostOps M} {cx : List Ref} {ag : Ref} {k : Nat} {fs fs' : List (Frame M.toSorts)} {σ σ' : M.Store}
    (h : GoesTo P H cx ag k fs σ fs' σ') (s : H.State) (n : Nat) : Comes P H ⟨fs, cx, ag, σ, s, n⟩ ⟨fs', cx, ag, σ', s, n + k⟩ :=
  comes_of_run (h s n 0 [])

/-- What a result is alike to, when it is one. -/
theorem Alike.of_ok {M : Model} {F : Filling M.toSorts} {R : M.Store → M.Store → Prop} {α β : Type} {to : α → β} {a : α} {σ : M.Store} {x : Res M α} {y : Res M β}
    (h : Alike F R to x y) (hx : x = .ok a σ) : ∃ τ, y = .ok (to a) τ ∧ R σ τ := by
  cases h with
  | ok hR => cases hx; exact ⟨_, rfl, hR⟩
  | fail => cases hx

/-! ## Calls that have a summary -/

section
variable {M : Model} {H : HostOps M}

/-- The configuration after a call that has a summary. -/
def Knowledge.call (K : Knowledge M.toSorts) (ss : List (Summary M)) (P : Machine.Program) (c : Config M H) : Option (Config M H) :=
  match c with
  | ⟨.alg alg pc L dst :: fs, cx, ag, σ, h, k⟩ => match fetch P alg pc with
    | some ⟨_, .call d f args⟩ => match K.evalArgs ⟨P, fs, cx, ag⟩ L args σ with
      | .ok vs σ' => match tooMuch σ' cx f vs, resolve ⟨P, fs, cx, ag⟩ σ' f vs with
        | none, .ok t => match t.lenient, summarized ss K t.alg t.args with
          | false, some v => some ⟨.alg alg (pc + 1) (setLocal L d v) dst :: fs, cx, ag, σ', h, k + 1⟩
          | _, _ => none
        | _, _ => none
      | _ => none
    | _ => none
  | _ => none

/-- The same knowledge is right of another filling, when that says the same of the unknowns. -/
theorem Filling.Knows.of_unknown {F G : Filling M.toSorts} {K : Knowledge M.toSorts} (hF : F.Knows K) (hK : K.Closed) (h : G.unknown = F.unknown) : G.Knows K where
  known r hr := by rw [h]; exact hF.known r hr
  has r s hr := by rw [h]; exact hF.has r s hr
  made op vs v w hm hv := by
    have hc := hK op vs v hm
    have same (r : Ref) (_ : (K.shape r).isSome = true) : F.unknown r = G.unknown r := (congrFun h r).symm
    rw [← shapesOf_map same hF.unknown_ne hc.1] at hv
    rw [← shapeOf_val same hF.unknown_ne hc.2]
    exact hF.made op vs v w hm hv

end

namespace Exact

open EcmaEngine

variable {p : Profile} {answers : Answers} {H H' : HostOps (withAnswers p answers)}

/-- Whether all addresses in a configuration are those of cells that it has. -/
def within (K : Knowledge sorts) (c : Config (withAnswers p answers) H) : Bool :=
  let σ : Store := c.store
  let frames : List (Frame sorts) := c.frames
  withinStore K σ.size σ && frames.all (K.withinFrame σ.size) && c.context.all (fun r => Nat.blt r σ.size) && Nat.blt c.agent σ.size

theorem context_agree {K : Knowledge sorts} {n : Nat} {F G : Filling sorts} (h : Agree K n F G) {cx : List Ref} (hc : cx.all (fun r => Nat.blt r n) = true) :
    cx.map F.addr = cx.map G.addr :=
  List.map_congr_left fun r hm => h.addr r (by simpa only [Nat.blt_eq] using List.all_eq_true.1 hc r hm)

/-- A configuration with other fillings that say the same of it. -/
theorem under_agree {K : Knowledge sorts} {HR HR' : Nat → Nat → H.State → H'.State → Prop} {F G : Filling sorts} {c : Config (withAnswers p answers) H}
    {d : Config (withAnswers p answers) H'} (hA : Agree K (show Store from c.store).size F G) (hw : within K c = true)
    (hu : Under (M := withAnswers p answers) F (Filled F) HR c d) (hs : Filled G c.store d.store) (hh : HR c.steps d.steps c.host d.host → HR' c.steps d.steps c.host d.host) :
    Under (M := withAnswers p answers) G (Filled G) HR' c d := by
  simp only [within, Bool.and_eq_true] at hw
  obtain ⟨⟨⟨_, hf⟩, hc⟩, ha⟩ := hw
  exact ⟨hu.frames.trans (hA.frames hf), hu.context.trans (context_agree hA hc), hu.agent.trans (hA.addr _ (by simpa only [Nat.blt_eq] using ha)), hs, hh hu.host⟩

variable {P : Machine.Program} {to : H'.Choice → H.Choice} {K : Knowledge sorts} {ss : List (Summary (withAnswers p answers))}
  {HR : (Ref → Option (LanguageValue sorts)) → Nat → Nat → H.State → H'.State → Prop}

/-- spec 025 FR5: where a call has a summary, the steps of the program come to what it says. They can leave Lists behind, so the cells that are made later are elsewhere. -/
theorem call_goes [AnswersFilled answers] (hss : ∀ s ∈ ss, s.Right P) (hk : ∀ u, Lasts (HR u)) (hK : Knowledge.Closed (M := withAnswers p answers) K) {F : Filling sorts}
    (hF : Filling.Knows (M := withAnswers p answers) F K)
    {c c' : Config (withAnswers p answers) H} {d : Config (withAnswers p answers) H'} (hc : K.call ss P c = some c') (hw : within K c' = true)
    (hu : Under (M := withAnswers p answers) F (Filled F) (HR F.unknown) c d) :
    ∃ d' G, Comes P H' d d' ∧ G.unknown = F.unknown ∧ Filling.Knows (M := withAnswers p answers) G K ∧
      Under (M := withAnswers p answers) G (Filled G) (HR G.unknown) c' d' := by
  have hs : Fills (withAnswers p answers) F (Filled F) := fills p answers F
  obtain ⟨fs, cx, ag, σ, h, k⟩ := c
  obtain ⟨gs, dx, bg, τ, h', k'⟩ := d
  obtain ⟨hf, hx, ha, hR, hh⟩ := hu
  simp only at hf hx ha hR hh
  subst hf hx ha
  rcases fs with _ | ⟨f, fs⟩
  · cases hc
  cases f with
  | resumed => cases hc
  | alg alg pc L dst =>
    simp only [Knowledge.call] at hc
    split at hc
    case h_2 => cases hc
    next p' d f args hl =>
    have he := evalArgs_alike (E := ⟨P, fs, cx, ag⟩) (L := L) hs hF args hR
    split at hc
    case h_2 => cases hc
    next vs σ' hv =>
    obtain ⟨τ₁, hy, hR₁⟩ := he.of_ok hv
    split at hc
    case h_2 => cases hc
    next t hm ht =>
    split at hc
    case h_2 => cases hc
    next v hlen hsum =>
    cases hc
    obtain ⟨q, hdef, hshort, hbind, hends⟩ := summarized_right hss hF hsum H' (cx.map F.addr) (F.addr ag) τ₁
    have first : GoesTo P H' (cx.map F.addr) (F.addr ag) 1 (.alg alg pc (F.locals L) dst :: fs.map F.frame) τ
        (.alg q.id 0 (initialLocals (t.args.map F.val) q.size) d :: .alg alg (pc + 1) (F.locals L) dst :: fs.map F.frame) τ₁ :=
      goes_to hl hy ((tooMuch_eq hs hF hR₁ cx f vs).trans hm) (resolve_sound hs hF hR₁ ht) hdef (by simp only [Filling.target, hlen]; exact hbind)
        (by unfold Proc.known; rw [hshort])
    obtain ⟨j, w, τ₂, rest, rfl, adds⟩ := hends d alg (pc + 1) (F.locals L) dst (fs.map F.frame) trivial
    have hw' := hw
    simp only [within, Bool.and_eq_true] at hw'
    obtain ⟨G, hG, hA, hR₂⟩ := Filled.later (K := K) hR₁ adds.grows hw'.1.1.1 hF.unknown_ne
    refine ⟨_, G, comes_of_goes (first.trans rest) h' k', hG, hF.of_unknown hK hG, ?_⟩
    have here : Under (M := withAnswers p answers) F (fun _ _ => True) (HR F.unknown)
        (⟨.alg alg (pc + 1) (setLocal L d v) dst :: fs, cx, ag, σ', h, k + 1⟩ : Config (withAnswers p answers) H)
        (⟨.alg alg (pc + 1) (setLocal (F.locals L) d (F.val v)) dst :: fs.map F.frame, cx.map F.addr, F.addr ag, τ₂, h', k' + (1 + j)⟩ : Config (withAnswers p answers) H') :=
      ⟨congrArg (fun L => Frame.alg alg (pc + 1) L dst :: fs.map F.frame) (F.setLocal_locals L d v), rfl, rfl, trivial, by rw [← Nat.add_assoc]; exact hk _ j hh⟩
    obtain ⟨⟨⟨_, hf⟩, hc⟩, ha⟩ := hw'
    exact ⟨here.frames.trans (hA.frames hf), here.context.trans (context_agree hA hc), here.agent.trans (hA.addr _ (by simpa only [Nat.blt_eq] using ha)), hR₂,
      by rw [hG]; exact here.host⟩

/-! ## The run -/

/-- Where the run needs a choice, if it comes there within the budget. -/
def follow (K : Knowledge sorts) (ss : List (Summary (withAnswers p answers))) (P : Machine.Program) (H : HostOps (withAnswers p answers)) :
    (budget : Nat) → Config (withAnswers p answers) H → Option (Config (withAnswers p answers) H)
  | 0, _ => none
  | n + 1, c => match K.call ss P c with
    | some c' => match within K c' with
      | true => follow K ss P H n c'
      | false => none
    | none => match K.step P H c with
      | .next c' => follow K ss P H n c'
      | .needs _ _ => some c
      | _ => none

theorem follow_sound [AnswersFilled answers] (hss : ∀ s ∈ ss, s.Right P) (hk : ∀ u, Lasts (HR u)) (hK : Knowledge.Closed (M := withAnswers p answers) K)
    (hH : ∀ F : Filling sorts, Filling.Knows (M := withAnswers p answers) F K → HostGoes H H' to F (Filled F) (HR F.unknown)) :
    ∀ {n : Nat} {F : Filling sorts} {c w : Config (withAnswers p answers) H} {d : Config (withAnswers p answers) H'}, follow K ss P H n c = some w →
      Filling.Knows (M := withAnswers p answers) F K → Under (M := withAnswers p answers) F (Filled F) (HR F.unknown) c d →
      ∃ w' G, Comes P H' d w' ∧ G.unknown = F.unknown ∧ Filling.Knows (M := withAnswers p answers) G K ∧
        Under (M := withAnswers p answers) G (Filled G) (HR G.unknown) w w' ∧ ∃ x f, K.step P H w = .needs x f
  | 0, _, _, _, _, h, _, _ => by cases h
  | n + 1, F, c, w, d, h, hF, hu => by
    unfold follow at h
    split at h
    · next c' hc =>
      split at h
      · next hw =>
        obtain ⟨d', G, hd, hG, hGK, hu'⟩ := call_goes hss hk hK hF hc hw hu
        obtain ⟨w', G', hw', hG', hGK', hu'', hn⟩ := follow_sound hss hk hK hH h hGK hu'
        exact ⟨w', G', hd.trans hw', hG'.trans hG, hGK', hu'', hn⟩
      · cases h
    · have hg := step_goes P (fills p answers F) hF (hH F hF) (hk _) hu
      split at h
      · next hc =>
        obtain ⟨d', hd, hu'⟩ := hg.next _ hc
        obtain ⟨w', G, hw', hG, hGK, hu'', hn⟩ := follow_sound hss hk hK hH h hF hu'
        exact ⟨w', G, .next hd hw', hG, hGK, hu'', hn⟩
      · next hc => cases h; exact ⟨d, F, .here, rfl, hF, hu, _, _, hc⟩
      · cases h

/-- What waits for a choice waits there with any values in the place of the unknowns, too, and goes on alike with each choice. -/
theorem waits_under [AnswersFilled answers] {F : Filling sorts} (hF : Filling.Knows (M := withAnswers p answers) F K) (hH : HostGoes H H' to F (Filled F) (HR F.unknown))
    (hk : Lasts (HR F.unknown))
    {w x : Config (withAnswers p answers) H} {w' : Config (withAnswers p answers) H'} {f : H.Choice → Option (Config (withAnswers p answers) H)}
    (hn : K.step P H w = .needs x f) (hu : Under (M := withAnswers p answers) F (Filled F) (HR F.unknown) w w') :
    ∃ f', step P H' w' = .needs w' f' ∧ ∀ ch, (f (to ch) = none ∧ f' ch = none) ∨
      ∃ c d, f (to ch) = some c ∧ f' ch = some d ∧ Under (M := withAnswers p answers) F (Filled F) (HR F.unknown) c d := by
  obtain ⟨y, f', hd, hc⟩ := (step_goes P (fills p answers F) hF hH hk hu).needs _ _ hn
  obtain rfl := needs_config hd
  exact ⟨f', hd, hc⟩

end Exact

end Facts
