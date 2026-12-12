import OMAReductions.R_oeis_a366870_R1
import Mathlib

-- Step oeis-a366870.R1.H2: hypothesis H2 of reduction oeis-a366870.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Filter Topology
open OMA.S_oeis_a366870


namespace OMA.AuxStep

open OMA.S_oeis_a366870

lemma upper (n : ℕ) : value n ≤ n := Nat.le_of_lt_succ (bounded n).isLt

lemma error (n : ℕ) : |(value n : ℝ) - OMA.S_oeis_a366870.slope * n| ≤ 8 * Real.sqrt n := by
  have hs : 0 ≤ OMA.S_oeis_a366870.slope ∧ OMA.S_oeis_a366870.slope ≤ 1 ∧ OMA.S_oeis_a366870.slope ^ 2 = 4 - 4 * OMA.S_oeis_a366870.slope := by
    unfold OMA.S_oeis_a366870.slope
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have hp := Real.sqrt_nonneg 2
    constructor
    · nlinarith
    constructor <;> nlinarith
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      have hz := upper 0
      simp [show value 0 = 0 by omega]
    | succ n =>
      let j := value n / 4
      have hu := upper n
      have hj : 4 * j ≤ value n ∧ value n ≤ 4 * j + 3 := by unfold j; omega
      have hj' : 4 * (j : ℝ) ≤ value n ∧ (value n : ℝ) ≤ 4 * j + 3 := by
        exact_mod_cast hj
      have hn := abs_le.mp (ih n (by omega))
      have he := abs_le.mp (ih j (by omega))
      have recEq : value (n+1) = n+1 - value j := by
        unfold value
        rw [bounded.eq_2]
        rfl
      have hsub : value j ≤ n+1 := by have := upper j; omega
      rw [recEq, Nat.cast_sub hsub, Nat.cast_add, Nat.cast_one]
      let r := Real.sqrt ((n : ℝ) + 1)
      have hr : 1 ≤ r := by
        exact Real.one_le_sqrt.mpr (by simp)
      have hnr : Real.sqrt n ≤ r := Real.sqrt_le_sqrt (by linarith)
      have hjr : Real.sqrt j ≤ r / 2 := by
        have h : (4 : ℝ) * j ≤ n := by exact_mod_cast (show 4 * j ≤ n by omega)
        unfold r
        apply Real.sqrt_le_iff.mpr
        constructor
        · positivity
        · nlinarith [Real.sq_sqrt (show 0 ≤ (n : ℝ) + 1 by positivity)]
      have hb : -(8*r+3) ≤ 4*(j : ℝ) - OMA.S_oeis_a366870.slope*n ∧
          4*(j : ℝ) - OMA.S_oeis_a366870.slope*n ≤ 8*r := by constructor <;> linarith
      have hl := mul_le_mul_of_nonneg_left hb.1 hs.1
      have hh := mul_le_mul_of_nonneg_left hb.2 hs.1
      have hm := mul_le_mul_of_nonneg_right hs.2.1 (show 0 ≤ r by linarith)
      have hq := congrArg (fun x : ℝ => x * n) hs.2.2
      apply abs_le.mpr
      constructor <;> linarith

end OMA.AuxStep

open OMA.S_oeis_a366870 Filter Topology

theorem OMA.solution : OMA.R_oeis_a366870_R1.H2 := by
  unfold OMA.R_oeis_a366870_R1.H2
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ?_ (tendsto_const_nhds (x := (8 : ℝ)) |>.div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  change ‖(value n : ℝ) / n - OMA.S_oeis_a366870.slope‖ ≤ 8 / Real.sqrt n
  rw [Real.norm_eq_abs, div_sub' hp.ne', mul_comm (n : ℝ), abs_div, abs_of_pos hp]
  apply le_trans (div_le_div_of_nonneg_right (OMA.AuxStep.error n) hp.le)
  apply le_of_eq
  apply (div_eq_div_iff hp.ne' (Real.sqrt_pos_of_pos hp).ne').mpr
  nlinarith [Real.sq_sqrt hp.le]
