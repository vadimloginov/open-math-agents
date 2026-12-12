import OMAStatements.S_mo_372029
import Mathlib

-- Problem: mo-372029
-- Upstream: https://mathoverflow.net/questions/372029
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_372029

theorem OMA.solution : type_of% @OMA.S_mo_372029.main := by
  intro N w hw s
  let F (c : Fin N → ℝ) : EuclideanSpace ℝ (Fin N) :=
    WithLp.toLp 2 (fun k => w k ^ s * c k)
  have weight (t : ℝ) (k : Fin N) : (w k ^ t) ^ 2 = w k ^ (2 * t) := by
    rw [two_mul, Real.rpow_add (hw k), sq]
  have normF (c : Fin N → ℝ) : homSobolevNorm w s c = ‖F c‖ := by
    simp [F, EuclideanSpace.norm_eq, Real.norm_eq_abs, mul_pow, weight, homSobolevNorm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c
    rw [normF, norm_eq_zero]
    constructor
    · intro h
      funext k
      have hk : w k ^ s * c k = 0 := congrArg (fun x : EuclideanSpace ℝ (Fin N) => x k) h
      exact (mul_eq_zero.mp hk).resolve_left (Real.rpow_pos_of_pos (hw k) s).ne'
    · rintro rfl
      ext k
      simp [F]
  · intro a c
    have h : F (a • c) = a • F c := by
      ext k
      simp [F, mul_left_comm]
    rw [normF, h, norm_smul, Real.norm_eq_abs, normF]
  · intro c d
    have h : F (c + d) = F c + F d := by
      ext k
      simp [F, mul_add]
    rw [normF, h, normF, normF]
    exact norm_add_le _ _
  · intro u v c
    unfold homSobolevNorm
    rw [Real.sq_sqrt (by
      apply Finset.sum_nonneg
      intro k _
      exact mul_nonneg (Real.rpow_pos_of_pos (hw k) _).le (sq_nonneg _))]
    have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun k => w k ^ u * c k) (fun k => w k ^ v * c k)
    simp only [mul_pow, weight] at h
    refine le_trans (Finset.sum_le_sum ?_) h
    intro k _
    rw [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), Real.rpow_add (hw k)]
    exact le_of_eq (by ring)
