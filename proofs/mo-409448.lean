import OMAStatements.S_mo_409448
import Mathlib

-- Problem: mo-409448
-- Upstream: https://mathoverflow.net/questions/409448
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open MeasureTheory


theorem OMA.solution : type_of% @OMA.S_mo_409448.main := by
  intro d ω D hD hc hs
  constructor
  · intro x j
    have hex (y : Fin d → ℝ) :
        D y j x = ∑ i, x i * D y i (Pi.single j (1 : ℝ)) := by
      have hx : (∑ i, x i • (Pi.single i (1 : ℝ) : Fin d → ℝ)) = x := by
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      calc
        _ = D y j (∑ i, x i • (Pi.single i (1 : ℝ) : Fin d → ℝ)) := congrArg (D y j) hx.symm
        _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, hs y j]
    simp_rw [← hex]
    have hd (t : ℝ) : HasDerivAt (fun s : ℝ => s * ω (s • x) j)
        (ω (t • x) j + t * D (t • x) j x) t := by
      have hr : HasDerivAt (fun s : ℝ => s • x) x t := by
        simpa using (hasDerivAt_id' t).smul_const x
      simpa [Pi.mul_def, Function.comp_def] using (hasDerivAt_id' t).mul ((hD (t • x) j).comp_hasDerivAt t hr)
    have hw : Continuous (fun y => ω y j) :=
      continuous_iff_continuousAt.mpr fun y => (hD y j).continuousAt
    have hi : Continuous (fun t : ℝ => ω (t • x) j + t * D (t • x) j x) :=
      (hw.comp (continuous_id.smul continuous_const)).add
        (continuous_id.mul (((hc j).comp (continuous_id.smul continuous_const)).clm_apply
          continuous_const))
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hd t) (hi.intervalIntegrable (0 : ℝ) 1)
  · intro U μ f hU hf
    apply setIntegral_congr_fun hU
    intro x hx
    simp only [hf x hx]
