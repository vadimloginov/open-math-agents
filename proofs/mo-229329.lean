import OMAStatements.S_mo_229329
import Mathlib

-- Problem: mo-229329
-- Upstream: https://mathoverflow.net/questions/229329
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_229329
open scoped unitInterval ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_229329.main := by
  have hp (m d : ℕ) (diffu : Vec d → Diffusion m d) (x : Vec d) (W : OMA.S_mo_229329.Path m)
      (t : I) : HasFDerivAt (picardOne diffu t x) ((diffu x).comp (increment t)) W :=
    (((diffu x).comp (increment t)).hasFDerivAt).const_add x
  constructor
  · intro m d diffu x W t
    refine ⟨?_, hasFDerivAt_const _ _, hasFDerivAt_id _, hp m d diffu x W t, ?_⟩
    · intro n q h0 hn
      rw [← map_sum, Finset.sum_range_sub (fun i => W (q i)), hn, h0]
      rfl
    · intro D hD
      exact (hasFDerivAt_id x).add
        ((ContinuousLinearMap.apply ℝ (Vec d) (increment t W)).hasFDerivAt.comp x hD)
  · let A : Diffusion 0 0 := (2 : ℝ) • ContinuousLinearMap.id ℝ (Vec 0)
    let H : OMA.S_mo_229329.Path 0 := ⟨fun s => (s : ℝ) • (1 : Vec 0), by fun_prop⟩
    refine ⟨fun _ => A, H, contDiff_const, ⟨‖A‖, norm_nonneg _, ?_⟩, ?_, ?_⟩
    · intro x
      exact le_mul_of_one_le_right (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg x))
    · intro s
      simp [H, intervalIntegral.integral_const]
    · intro x W
      rw [(hp 0 0 (fun _ => A) x W 1).fderiv]
      intro h
      have e := congrFun h 0
      norm_num [A, increment, H] at e
