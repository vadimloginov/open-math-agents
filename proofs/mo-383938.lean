import OMAStatements.S_mo_383938
import Mathlib

-- Problem: mo-383938
-- Upstream: https://mathoverflow.net/questions/383938
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_383938 Filter Real

theorem OMA.solution : type_of% @OMA.S_mo_383938.main := by
  have bounds (n : ℕ) (hn : 3 ≤ n) :
      0 < π / (n : ℝ) ∧ π / (n : ℝ) ≤ π / 2 := by
    have h : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    exact ⟨by positivity, div_le_div_of_nonneg_left pi_pos.le (by norm_num) h⟩
  have nn (n : ℕ) (hn : 3 ≤ n) : 0 ≤ cos (π / (n : ℝ)) := by
    obtain ⟨hp, hu⟩ := bounds n hn
    exact cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hu⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [jonesIndex, cos_pi_div_three]
  · norm_num [jonesIndex, cos_pi_div_four, div_pow, Real.sq_sqrt]
  · norm_num [jonesIndex, cos_pi_div_six, div_pow, Real.sq_sqrt]
  · intro m n hm hmn
    have h : π / (n : ℝ) < π / (m : ℝ) :=
      div_lt_div_of_pos_left pi_pos (by positivity) (by exact_mod_cast hmn)
    have hc := cos_lt_cos_of_nonneg_of_le_pi_div_two
      (bounds n (by omega)).1.le (bounds m hm).2 h
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hc (nn m hm) (by decide : 2 ≠ 0))
      (by norm_num : (0 : ℝ) < 4)
  · intro n hn
    obtain ⟨hp, hu⟩ := bounds n hn
    have hc := cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl hu hp
    rw [cos_zero] at hc
    unfold jonesIndex
    nlinarith [nn n hn]
  · have h : Tendsto (fun n : ℕ => π / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    unfold jonesIndex
    simpa [Function.comp_def] using (((Real.continuous_cos.tendsto 0).comp h).pow 2).const_mul (4 : ℝ)
