import OMAStatements.S_mo_199122
import Mathlib

-- ID: mo-199122
-- UTC: 2026-12-26T18:40:29Z
-- SHA: 5dfc339dcea0c21f1dbbb7929338923da412da9b
-- Model: GPT-6

open OMA.S_mo_199122

-- This covers quotients admitting a homomorphic section. The general
-- amenable kernel case and the obstruction for SL(3, Z) remain open here.
theorem OMA.partial_1 {G H : Type} [Group G] [Group H]
    (s : H →* G) (hs : Function.Injective s)
    (hG : HasApproximationProperty G) : HasApproximationProperty H := by
  classical
  intro m l hl ε hε
  let e : H ↪ G := ⟨s, hs⟩
  let R : (G → ℂ) →ₗ[ℂ] (H → ℂ) :=
    { toFun := fun f h => f (s h)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hR : ∀ i, IsPredualFunctional ((l i).comp R) := by
    intro i δ hδ
    obtain ⟨a, ha⟩ := hl i δ hδ
    refine ⟨a.embDomain e, ?_⟩
    intro f hf
    rw [Finsupp.sum_embDomain]
    apply ha (R f)
    intro n x M
    simpa only [Function.Embedding.trans_apply, e, Function.Embedding.coeFn_mk,
      R, LinearMap.coe_mk, AddHom.coe_mk, map_mul, map_inv] using hf n (x.trans e) M
  obtain ⟨u, hu⟩ := hG m _ hR ε hε
  refine ⟨Finsupp.comapDomain s u hs.injOn, ?_⟩
  intro i
  have he : (⇑(Finsupp.comapDomain s u hs.injOn) - 1 : H → ℂ) = R (⇑u - 1) := by
    ext h
    simp [Finsupp.comapDomain_apply, R]
  rw [he]
  exact hu i
