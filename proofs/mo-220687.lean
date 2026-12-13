import OMAStatements.S_mo_220687
import Mathlib

-- Problem: mo-220687
-- Upstream: https://mathoverflow.net/questions/220687
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory Filter

theorem OMA.solution : type_of% @OMA.S_mo_220687.main := by
  constructor
  · intro X hc f
    rcases X.eq_empty_or_nonempty with h | h
    · exact ⟨fun _ => 0, h ▸ Set.empty_subset _⟩
    obtain ⟨x, rfl⟩ := hc.exists_eq_range h
    have hr (n : ℕ) := exists_rat_btwn
      (sub_lt_self (x n) (show (0 : ℝ) < 2 ^ (-(f n : ℤ)) by positivity))
    choose a ha using hr
    refine ⟨a, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact Set.mem_iUnion.mpr ⟨n, (ha n).2, sub_lt_iff_lt_add.mp (ha n).1⟩
  · intro X hx
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 2⁻¹ by norm_num) (by norm_num)).mul_const ((1 - (2 : ℝ)⁻¹)⁻¹)
    have hl := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
    rw [zero_mul, ENNReal.ofReal_zero] at hl
    refine le_antisymm (ge_of_tendsto hl (Eventually.of_forall fun k => ?_)) bot_le
    obtain ⟨a, ha⟩ := hx (fun n => k + n)
    have hs := (hasSum_geometric_of_lt_one
      (show (0 : ℝ) ≤ 2⁻¹ by norm_num) (by norm_num)).mul_left ((2 : ℝ)⁻¹ ^ k)
    refine (measure_mono ha).trans ((measure_iUnion_le _).trans ?_)
    simp only [Function.comp_apply, Real.volume_Ioo, add_sub_cancel_left,
      zpow_neg, zpow_natCast, pow_add, mul_inv, ← inv_pow]
    rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs.summable]
