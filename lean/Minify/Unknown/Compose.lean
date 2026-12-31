import Minify.Unknown.Step

/-!
# One renaming of addresses after another

If a store is another one with its cells elsewhere, and a third one is that one with its cells elsewhere, then the third is the first with its cells
elsewhere (spec 020 FR2).
-/

namespace Minify

open Ecma Ecma.Machine

section
variable {S : Sorts}

theorem LanguageValue.same {v w : LanguageValue S} (h : v.val = w.val) : v = w := by cases v; cases w; cases h; rfl

namespace Filling

/-- From each address to where `F` has it, and from there to where `G` has that. -/
def comp (G F : Filling S) : Filling S where
  addr r := G.addr (F.addr r)
  addr_inj h := F.addr_inj (G.addr_inj h)
  unknown _ := none

theorem comp_pure (G F : Filling S) : (G.comp F).Pure := fun _ => rfl

variable {F G : Filling S} (hF : F.Pure) (hG : G.Pure)
include hF hG

mutual
theorem comp_val : ∀ v : Val S, (G.comp F).val v = G.val (F.val v)
  | .sym r => by rw [(comp_pure G F).sym, hF.sym, hG.sym]; rfl
  | .completion t v w => by simp only [val, comp_val v, comp_val w]
  | .closure a vs => by simp only [val, comp_vals vs]
  | .prop o k => by simp only [val, comp_val k]; rfl
  | .rest vs => by simp only [val, comp_vals vs]
  | .undefined | .null | .bool _ | .str _ | .num _ | .big _ | .obj _ | .math _ | .enum _ | .list _ | .record _ | .alg _ | .node _ _ | .text _ | .real _
  | .charSet _ | .interval _ _ _ | .absent => rfl
theorem comp_vals : ∀ vs : List (Val S), (G.comp F).vals vs = G.vals (F.vals vs)
  | [] => rfl
  | v :: vs => by simp only [vals, comp_val v, comp_vals vs]
end

theorem comp_map (vs : List (Val S)) : vs.map (G.comp F).val = (vs.map F.val).map G.val := by
  rw [List.map_map]; exact List.map_congr_left fun v _ => comp_val hF hG v

theorem comp_lang (v : LanguageValue S) : (G.comp F).lang v = G.lang (F.lang v) := LanguageValue.same (comp_val hF hG v.val)

theorem comp_property (p : Property S) : (G.comp F).property p = G.property (F.property p) := by
  cases p <;> simp only [property, comp_lang hF hG]

theorem comp_binding (b : Binding S) : (G.comp F).binding b = G.binding (F.binding b) := by
  cases b <;> simp only [binding, comp_lang hF hG, comp_val hF hG]

omit hF hG in
theorem comp_key (k : Key S) : (G.comp F).key k = G.key (F.key k) := by cases k <;> rfl

theorem comp_frame (f : Frame S) : (G.comp F).frame f = G.frame (F.frame f) := by
  cases f with
  | alg id pc L d => simp only [frame, locals, comp_map hF hG]
  | resumed c d => rfl

theorem comp_fields (fs : List (Name × Val S)) : (G.comp F).fields fs = G.fields (F.fields fs) := by
  unfold fields
  rw [List.map_map]
  exact List.map_congr_left fun p _ => by simp only [comp_val hF hG, Function.comp]

end Filling

end

namespace Exact

open EcmaEngine

variable {F G : Filling sorts} {σ τ υ : Store}

theorem CellFilled.comp (hF : F.Pure) (hG : G.Pure) {c d e : Cell} (h : CellFilled F c d) (h' : CellFilled G d e) : CellFilled (G.comp F) c e where
  kind := h'.kind.trans h.kind
  fields := by rw [h'.fields, h.fields, Filling.comp_fields hF hG]
  elems := by rw [h'.elems, h.elems, Filling.comp_map hF hG]
  props := by
    rw [h'.props, h.props, List.map_map]
    exact List.map_congr_left fun p _ => by simp only [Function.comp, Filling.comp_key, Filling.comp_property hF hG]
  bindings := by
    rw [h'.bindings, h.bindings, List.map_map]
    exact List.map_congr_left fun p _ => by simp only [Function.comp, Filling.comp_binding hF hG]
  suspended := by
    rw [h'.suspended, h.suspended, List.map_map]
    exact List.map_congr_left fun f _ => by simp only [Function.comp, Filling.comp_frame hF hG]

theorem Filled.comp (hF : F.Pure) (hG : G.Pure) (h : Filled F σ τ) (h' : Filled G τ υ) : Filled (G.comp F) σ υ where
  next k := by show G.addr (F.addr (σ.size + k)) = _; rw [h.next, h'.next]
  cells r := by
    have h₁ := h.cells r
    have h₂ := h'.cells (F.addr r)
    show AtFilled (G.comp F) (σ.cell? r) (υ.cell? (G.addr (F.addr r)))
    revert h₁ h₂
    generalize σ.cell? r = c, τ.cell? (F.addr r) = d, υ.cell? (G.addr (F.addr r)) = e
    intro h₁ h₂
    cases h₁ with
    | none => cases h₂; exact .none
    | some h₁ => cases h₂ with
      | some h₂ => exact .some (h₁.comp hF hG h₂)

end Exact

/-- The same of configurations. The hosts have to agree on what comes of their relations. -/
theorem Under.comp {M : Model} {H : HostOps M} {F G : Filling M.toSorts} {R R' R'' : M.Store → M.Store → Prop} {HR HR' HR'' : Nat → Nat → H.State → H.State → Prop}
    (hF : F.Pure) (hG : G.Pure) {c d e : Config M H} (h : Under F R HR c d) (h' : Under G R' HR' d e) (hR : R c.store d.store → R' d.store e.store → R'' c.store e.store)
    (hH : HR c.steps d.steps c.host d.host → HR' d.steps e.steps d.host e.host → HR'' c.steps e.steps c.host e.host) : Under (G.comp F) R'' HR'' c e where
  frames := by rw [h'.frames, h.frames, List.map_map]; exact List.map_congr_left fun f _ => (Filling.comp_frame hF hG f).symm
  context := by rw [h'.context, h.context, List.map_map]; rfl
  agent := by rw [h'.agent, h.agent]; rfl
  store := hR h.store h'.store
  host := hH h.host h'.host

end Minify
