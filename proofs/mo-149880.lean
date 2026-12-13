import OMAStatements.S_mo_149880
import Mathlib

-- Problem: mo-149880
-- Upstream: https://mathoverflow.net/questions/149880
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_149880.main := by
  intro Z V _ _ _ _ c K h
  let f := (QuotientAddGroup.kerLift c).toIntLinearMap
  have hf : Function.Injective f := QuotientAddGroup.kerLift_injective c
  have hi : Function.Injective (f.liftBaseChange ℚ) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalizedModule.surj (nonZeroDivisors ℤ)
      (TensorProduct.mk ℤ ℚ (Z ⧸ c.ker) 1) x
    change (s : ℤ) • x = (1 : ℚ) ⊗ₜ[ℤ] a at hs
    have ha : a = 0 := by
      apply hf
      rw [map_zero, ← LinearMap.liftBaseChange_one_tmul ℚ f, ← hs, map_zsmul, hx, smul_zero]
    rw [ha, TensorProduct.tmul_zero] at hs
    have hn : (s : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp s.property
    rw [← Int.cast_smul_eq_zsmul ℚ] at hs
    exact (smul_eq_zero.mp hs).resolve_left (by exact_mod_cast hn)
  have := Module.Finite.of_injective _ hi
  let g := (QuotientAddGroup.map c.ker K (AddMonoidHom.id Z) h).toIntLinearMap
  have hg : Function.Surjective g :=
    QuotientAddGroup.map_surjective_of_surjective c.ker K (AddMonoidHom.id Z)
      (QuotientAddGroup.mk_surjective) h
  have hs := LinearMap.baseChange_surjective ℚ hg
  exact ⟨Module.Finite.of_surjective _ hs,
    (LinearMap.finrank_le_finrank_of_surjective hs).trans
      (LinearMap.finrank_le_finrank_of_injective hi)⟩
