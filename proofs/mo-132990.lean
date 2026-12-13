import OMAStatements.S_mo_132990
import Mathlib

-- Problem: mo-132990
-- Upstream: https://mathoverflow.net/questions/132990
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_132990.main := by
  constructor
  · intro l hl G D
    have hr := Real.sqrt_pos.mpr hl
    have scale (t : ℝ) : HasDerivAt (fun s => Real.sqrt l * s) (Real.sqrt l) t := by
      simpa using (hasDerivAt_id' t).const_mul (Real.sqrt l)
    refine ⟨by simp [G], ?_, ?_, ?_, ?_⟩
    · intro t ht
      have pos := lt_mem_nhds ht
      constructor
      · simp only [D, if_pos ht.le]
        have h := (scale t).sin.div_const (Real.sqrt l)
        rw [mul_div_cancel_right₀ _ hr.ne'] at h
        apply h.congr_of_eventuallyEq
        filter_upwards [pos] with s hs using if_pos (le_of_lt hs)
      · simp only [G, if_pos ht.le]
        have h := (scale t).cos
        rw [show -l * (Real.sin (Real.sqrt l * t) / Real.sqrt l) =
            -Real.sin (Real.sqrt l * t) * Real.sqrt l by
              field_simp
              rw [Real.sq_sqrt hl.le]]
        apply h.congr_of_eventuallyEq
        filter_upwards [pos] with s hs using if_pos (le_of_lt hs)
    · intro t ht
      simp only [G, D, if_neg ht.not_ge, mul_zero]
      constructor <;> apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq <;>
        filter_upwards [gt_mem_nhds ht] with s hs using if_neg (not_le_of_gt hs)
    · have h : ContinuousAt (fun s => Real.cos (Real.sqrt l * s)) 0 := by fun_prop
      have hh := h.continuousWithinAt (s := Set.Ioi 0) |>.tendsto
      simp only [mul_zero, Real.cos_zero] at hh
      apply hh.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs using (if_pos (le_of_lt hs)).symm
    · apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs using (if_neg (not_le_of_gt hs)).symm
  · intro l t f g k hl hf hg
    have h : HasDerivAt (fun s => Real.sqrt l * s) (Real.sqrt l) t := by
      simpa using (hasDerivAt_id' t).const_mul (Real.sqrt l)
    refine ⟨?_, ?_, (mul_add _ _ _).symm⟩
    · rw [mul_comm (Real.sqrt l) (g _)]
      exact hf.comp t h
    · have hh := (hg.comp t h).const_mul (Real.sqrt l)
      rw [mul_comm (k _) (Real.sqrt l), ← mul_assoc, Real.mul_self_sqrt hl.le] at hh
      exact hh
