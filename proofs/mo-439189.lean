import OMAStatements.S_mo_439189
import Mathlib

-- Problem: mo-439189
-- Upstream: https://mathoverflow.net/questions/439189
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped TensorProduct


theorem OMA.solution : type_of% @OMA.S_mo_439189.main := by
  intro V _ _ J h Jc P M
  have sq : Jc.comp Jc = -LinearMap.id := by
    unfold Jc
    rw [← LinearMap.baseChange_comp, h, LinearMap.baseChange_neg, LinearMap.baseChange_id]
  have sqx (x) : Jc (Jc x) = -x := LinearMap.congr_fun sq x
  have ep (x) : Jc (P x) = Complex.I • P x := by
    simp only [P, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
      map_smul, map_sub, sqx, smul_neg, smul_comm Complex.I ((2 : ℂ)⁻¹),
      smul_sub, smul_smul Complex.I Complex.I, Complex.I_mul_I, neg_one_smul]
    module
  have em (x) : Jc (M x) = (-Complex.I) • M x := by
    simp only [M, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
      map_smul, map_add, sqx, smul_neg, neg_smul, smul_comm Complex.I ((2 : ℂ)⁻¹),
      smul_add, smul_smul Complex.I Complex.I, Complex.I_mul_I]
    module
  refine ⟨sq, ?_, ?_, ?_, ?_, LinearMap.ext ep, LinearMap.ext em, ?_⟩
  · apply LinearMap.ext
    intro x
    change (2 : ℂ)⁻¹ • (P x - Complex.I • Jc (P x)) = P x
    rw [ep, smul_smul, Complex.I_mul_I, neg_one_smul]
    module
  · apply LinearMap.ext
    intro x
    change (2 : ℂ)⁻¹ • (M x + Complex.I • Jc (M x)) = M x
    rw [em, neg_smul, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul]
    module
  · apply LinearMap.ext
    intro x
    simp only [P, M, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply]
    module
  · apply LinearMap.ext
    intro x
    change (2 : ℂ)⁻¹ • (M x - Complex.I • Jc (M x)) = 0
    rw [em, neg_smul, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul]
    module
  · intro g hg
    have hc : (g.baseChange ℂ).comp Jc = Jc.comp (g.baseChange ℂ) := by
      unfold Jc
      rw [← LinearMap.baseChange_comp, hg, LinearMap.baseChange_comp]
    have hx (x) : g.baseChange ℂ (Jc x) = Jc (g.baseChange ℂ x) :=
      LinearMap.congr_fun hc x
    constructor <;> apply LinearMap.ext <;> intro x <;>
      simp only [P, M, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
        LinearMap.sub_apply, LinearMap.id_apply, map_smul, map_add, map_sub, hx]
