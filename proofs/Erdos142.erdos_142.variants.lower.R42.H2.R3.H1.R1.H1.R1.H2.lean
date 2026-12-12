import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H2_R3_H1_R1_H1_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R42.H2.R3.H1.R1.H1.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R42.H2.R3.H1.R1.H1.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Asymptotics Erdos142 Filter
open scoped Topology
open Erdos142 Filter
open OMA.R_Erdos142_erdos_142_variants_lower_R42
open scoped BigOperators
open Erdos142


theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R3_H1_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R3_H1_R1_H1_R1.H2
  let f (n : ℕ) := 1 / ((n : ℝ) * Real.log n ^ 2)
  have hs : Summable f := by
    apply (summable_condensed_iff_of_eventually_nonneg (f := f) ?_ ?_).mp
    · have h := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_right
        (1 / Real.log 2 ^ 2)
      convert! h using 1
      funext k
      unfold f
      push_cast
      rw [Real.log_pow, mul_pow, div_mul_div_comm]
      rw [← mul_div_assoc, mul_div_mul_left _ _ (by positivity : (2 : ℝ) ^ k ≠ 0),
        one_mul]
    · exact Filter.Eventually.of_forall fun n => by change 0 ≤ f n; unfold f; positivity
    · filter_upwards [Filter.eventually_gt_atTop (1 : ℕ)] with m hm
      have hl := Real.log_pos (show (1 : ℝ) < m by exact_mod_cast hm)
      unfold f
      gcongr <;> first | positivity | omega
  simpa [f] using (summable_nat_add_iff 2).mpr hs
