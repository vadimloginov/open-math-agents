import OMAStatements.S_mo_86419
import Mathlib

-- ID: mo-86419
-- UTC: 2026-12-22T14:55:08Z
-- Source: 2bff5bd742336a71c3a0d6a9b864824aa868fb60
-- Upstream: 301d692683ae59f4894b6a117f6bc3d223db6d6b
-- Model: GPT-6

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_86419.main := by
  intro V W _ _ _ _
  let ev (a : V) : (V →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => x a
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let f (a : V) := SymmetricAlgebra.lift (ev a)
  refine ⟨LinearMap.pi fun a => TensorProduct.lift
    ((f a).toLinearMap.smulRight (LinearMap.id : W →ₗ[ℝ] W)), ?_⟩
  intro i x ω a
  change f a (∏ k, SymmetricAlgebra.ι ℝ _ (x k)) • ω = _
  simp [f, map_prod, SymmetricAlgebra.lift_ι_apply, ev]
