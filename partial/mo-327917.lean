import OMAStatements.S_mo_327917
import Mathlib

-- ID: mo-327917
-- UTC: 2026-12-25T23:52:05Z
-- Source: 0dc1360ce7588103188bc5e2d329242959d1a6e5
-- Model: GPT-6
-- It remains to construct an atlas with locally extendible transitions
-- on every topological three-manifold with boundary.
open OMA.S_mo_327917 Topology TopologicalSpace Set
open scoped ContDiff Manifold

theorem OMA.partial_1 (e : OpenPartialHomeomorph HalfSpace HalfSpace)
    (h : ∀ x ∈ e.source, ∃ V : Set E, IsOpen V ∧ x.val ∈ V ∧
      ∃ g : E → E, ContDiffOn ℝ ∞ g V ∧
        ∀ y ∈ e.source, y.val ∈ V → g y.val = (e y).val) :
    HasSmoothExtension e := by
  classical
  let P (V : Set E) := ∃ g : E → E, ContDiffOn ℝ ∞ g V ∧
    ∀ y ∈ e.source, y.val ∈ V → g y.val = (e y).val
  let U : Opens E := ⟨⋃₀ {V | IsOpen V ∧ P V}, isOpen_sUnion fun _ hv => hv.1⟩
  have sub : (fun x : HalfSpace => x.val) '' e.source ⊆ (U : Set E) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨V, ho, hv, hg⟩ := h x hx
    exact mem_sUnion.mpr ⟨V, ⟨ho, hg⟩, hv⟩
  let t (x : U) : Set E := {v | ∀ y ∈ e.source, y.val = x.val → v = (e y).val}
  have cv : ∀ x, Convex ℝ (t x) := by
    intro x u hu v hv a b _ _ hab y hy he
    rw [hu y hy he, hv y hy he, ← add_smul, hab, one_smul]
  letI : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  obtain ⟨f, hf⟩ := exists_contMDiffMap_forall_mem_convex_of_local
      (n := ⊤) 𝓘(ℝ, E) cv (by
        intro x
        obtain ⟨V, ⟨ho, g, hg, he⟩, hx⟩ := mem_sUnion.mp x.property
        refine ⟨Subtype.val ⁻¹' V, (ho.preimage continuous_subtype_val).mem_nhds hx,
          g ∘ Subtype.val, hg.contMDiffOn.comp contMDiff_subtype_val.contMDiffOn
            (fun _ hy => hy), ?_⟩
        intro z hz y hy ey
        change g z.val = _
        rw [← ey]
        exact he y hy (ey.symm ▸ (show z.val ∈ V from hz)))
  let F : E → E := Function.extend (Subtype.val : U → E) f 0
  have eq : (fun x : U => F x.val) = f := Function.extend_comp Subtype.val_injective _ _
  refine ⟨U, U.isOpen, sub, F, ?_, ?_⟩
  · apply contMDiffOn_iff_contDiffOn.mp
    intro x hx
    apply ContMDiffAt.contMDiffWithinAt
    apply (contMDiffAt_subtype_iff (U := U) (x := ⟨x, hx⟩) (f := F)).mp
    rw [eq]
    exact f.contMDiff _
  · intro y hy
    let x : U := ⟨y.val, sub ⟨y, hy, rfl⟩⟩
    exact (congrFun eq x).trans (hf x y hy rfl)
