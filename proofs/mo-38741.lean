import OMAStatements.S_mo_38741
import Mathlib

-- Problem: mo-38741
-- Upstream: https://mathoverflow.net/questions/38741
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_38741.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ _ n M hM a b
    unfold OMA.S_mo_38741.cartierEquation
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
    have : (b / a)⁻¹ * OMA.S_mo_38741.jacobian M hM = (b / (a * OMA.S_mo_38741.jacobian M hM))⁻¹ := by
      simp only [div_eq_mul_inv, mul_inv, inv_inv]; ac_rfl
    rw [this, inv_mem_iff]
  · intro R _ _ n M hM P Q
    have hP : IsUnit P.val.det := (Matrix.isUnit_iff_isUnit_det _).mp P.isUnit
    have hQ : IsUnit Q.val.det := (Matrix.isUnit_iff_isUnit_det _).mp Q.isUnit
    have h' : (P.val * M * Q.val).det ≠ 0 := by
      rw [Matrix.det_mul, Matrix.det_mul]
      exact mul_ne_zero (mul_ne_zero hP.ne_zero hM) hQ.ne_zero
    refine ⟨h', ?_⟩
    unfold OMA.S_mo_38741.cartierEquation
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
    refine ⟨(hP.unit * hQ.unit)⁻¹, ?_⟩
    apply Units.ext
    have hm : algebraMap R (FractionRing R) M.det ≠ 0 :=
      fun h => hM (IsFractionRing.to_map_eq_zero_iff.mp h)
    simp [OMA.S_mo_38741.jacobian, Matrix.det_mul]
    rw [mul_assoc, mul_comm _ (algebraMap R (FractionRing R) M.det), ← mul_assoc,
      mul_assoc _ (algebraMap R (FractionRing R) M.det), mul_inv_cancel_left₀ hm]
  · intro h
    unfold OMA.S_mo_38741.cartierEquation at h
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at h
    obtain ⟨u, hu⟩ := h
    have hu2 := congrArg Units.val hu
    simp [OMA.S_mo_38741.affineLineCoordinate, OMA.S_mo_38741.jacobian] at hu2
    have hX : algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) Polynomial.X ≠ 0 :=
      fun h => Polynomial.X_ne_zero (IsFractionRing.to_map_eq_zero_iff.mp h)
    have h3 : algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) (u.val * Polynomial.X) =
        algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) 1 := by
      rw [map_mul, hu2, inv_mul_cancel₀ hX, map_one]
    have h4 := IsFractionRing.injective (Polynomial ℚ) (FractionRing (Polynomial ℚ)) h3
    exact Polynomial.not_isUnit_X ⟨⟨Polynomial.X, u.val, by rw [mul_comm]; exact h4, h4⟩, rfl⟩
