import OMAStatements.S_mo_369329
import Mathlib

-- Problem: mo-369329
-- Upstream: https://mathoverflow.net/questions/369329
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open ContinuousMap Asymptotics

theorem OMA.solution : type_of% @OMA.S_mo_369329.main := by
  intro φ
  let f : C(ℝ, ℂ) := ⟨φ, φ.continuous⟩
  let F := fun n : ℤ => f.comp (ContinuousMap.addRight (n • (1 : ℝ)))
  have hs : Summable F := by
    apply summable_of_locally_summable_norm
    intro K
    have h := summable_of_isBigO (Real.summable_abs_int_rpow (one_lt_two : (1 : ℝ) < 2))
      ((isBigO_norm_restrict_cocompact f (zero_lt_two : (0 : ℝ) < 2)
        (φ.isBigO_cocompact_rpow (-2)) K).comp_tendsto Int.tendsto_coe_cofinite)
    simpa only [F, zsmul_eq_mul, mul_one, Function.comp_def] using h
  have he (x : ℝ) : HasSum (fun n : ℤ => φ (x - (n : ℝ))) ((∑' n, F n) x) := by
    have h := (Equiv.neg ℤ).hasSum_iff.mpr (ContinuousMap.hasSum_apply hs.hasSum x)
    simpa [F, f, Function.comp_def, zsmul_eq_mul, sub_eq_add_neg] using h
  refine ⟨fun x => (he x).summable.norm, ?_⟩
  have e : OMA.S_mo_369329.periodize φ = ⇑(∑' n, F n) := funext fun x => (he x).tsum_eq
  rw [e]
  exact ⟨f.periodic_tsum_comp_add_zsmul 1, (∑' n, F n).continuous⟩
