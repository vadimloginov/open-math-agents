import OMAStatements.S_mo_98860
import Mathlib

-- Problem: mo-98860
-- Upstream: https://mathoverflow.net/questions/98860
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_98860.main := by
  intro n A b hA hb c s
  have hc : 0 < c := by
    simpa only [star_trivial] using hA.inv.dotProduct_mulVec_pos hb
  have hs : b ⬝ᵥ s = 1 := by
    unfold s
    rw [dotProduct_smul, smul_eq_mul]
    exact inv_mul_cancel₀ hc.ne'
  have ha : A *ᵥ s = c⁻¹ • b := by
    unfold s
    rw [mulVec_smul, mulVec_mulVec, A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp hA.isUnit),
      one_mulVec]
  have cross (x : Fin n → ℝ) (hx : b ⬝ᵥ x = 1) : x ⬝ᵥ (A *ᵥ s) = c⁻¹ := by
    rw [ha, dotProduct_smul, dotProduct_comm x b, hx, smul_eq_mul, mul_one]
  refine ⟨hc, hs, cross s hs, ?_⟩
  intro x hx
  by_cases he : x = s
  · subst x
    exact ⟨le_rfl, iff_of_true rfl rfl⟩
  have ht : Aᵀ = A := by simpa using hA.isHermitian.eq
  have hy : s ⬝ᵥ (A *ᵥ x) = c⁻¹ := by
    rw [dotProduct_mulVec, ← mulVec_transpose, ht, dotProduct_comm, cross x hx]
  have hp : 0 < (x - s) ⬝ᵥ (A *ᵥ (x - s)) := by
    simpa only [star_trivial] using hA.dotProduct_mulVec_pos (sub_ne_zero.mpr he)
  rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hy, cross x hx,
    cross s hs, sub_self, sub_zero, sub_pos] at hp
  rw [cross s hs]
  exact ⟨hp.le, iff_of_false hp.ne' he⟩
