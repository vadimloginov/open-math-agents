import OMAStatements.S_mo_36336
import Mathlib

-- Problem: mo-36336
-- Upstream: https://mathoverflow.net/questions/36336
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_36336

theorem OMA.solution : type_of% @OMA.S_mo_36336.main := by
  have small (u : ℝ) (hu : 1 < u) : u⁻¹ ≤ 1 := by
    exact inv_le_one_of_one_le₀ hu.le
  constructor
  · intro u s hu hs v w hv
    have hp : 0 < u := by linarith
    have hl := Real.log_pos hu
    have hs' : |s| = 1 := by rcases hs with rfl | rfl <;> simp
    rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [quadMahler, abs_mul, hs', abs_inv, abs_of_pos hp, Real.log_inv,
        abs_of_pos hl, max_eq_right hu.le, max_eq_left (small _ hu), Real.exp_log hp]
  · intro c C hc hC
    obtain ⟨t, ht⟩ := exists_nat_gt (max 1 (Real.exp (Real.log C / (1 - c))) * 2)
    have ht1 : (1 : ℝ) < (t : ℝ) / 2 := by
      linarith [le_max_left (1 : ℝ) (Real.exp (Real.log C / (1 - c)))]
    have ht' : (1 : ℝ) ≤ t := by linarith
    refine ⟨t, by exact_mod_cast ht', ?_⟩
    let d := Real.sqrt ((t : ℝ) ^ 2 + 4)
    let u := ((t : ℝ) + d) / 2
    have hd : d ^ 2 = (t : ℝ) ^ 2 + 4 := Real.sq_sqrt (by positivity)
    have htu : (t : ℝ) / 2 ≤ u := by
      unfold u
      linarith [show 0 ≤ d from Real.sqrt_nonneg _]
    have hu := ht1.trans_le htu
    have hp : 0 < u := by linarith
    have hb : ((t : ℝ) - d) / 2 = -u⁻¹ := by
      rw [← neg_one_mul, ← div_eq_mul_inv, eq_div_iff hp.ne']
      unfold u
      nlinarith
    have hm : quadMahler u (-u⁻¹) = u := by
      simp [quadMahler, abs_inv, abs_of_pos hp, max_eq_right hu.le, max_eq_left (small _ hu)]
    have he : Real.exp (Real.log C / (1 - c)) < u := by
      linarith [le_max_right (1 : ℝ) (Real.exp (Real.log C / (1 - c)))]
    have hlog := (div_lt_iff₀ (sub_pos.mpr hc)).mp ((Real.lt_log_iff_exp_lt hp).mpr he)
    refine ⟨?_, hb, hu, ?_, ?_⟩
    · change u ^ 2 - (t : ℝ) * u - 1 = 0
      unfold u
      nlinarith
    · change quadMahler u (((t : ℝ) - d) / 2) = Real.exp (Real.log u)
      rw [hb, hm, Real.exp_log hp]
    · change C * Real.exp (c * Real.log u) < quadMahler u (((t : ℝ) - d) / 2)
      rw [hb, hm, ← Real.exp_log hC, ← Real.exp_add, ← Real.lt_log_iff_exp_lt hp]
      linarith
