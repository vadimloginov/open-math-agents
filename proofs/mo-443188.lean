import OMAStatements.S_mo_443188
import Mathlib

-- Problem: mo-443188
-- Upstream: https://mathoverflow.net/questions/443188
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_443188

open OMA.S_mo_443188

lemma spatial (t x : ℝ) :
    HasDerivAt (heatKernel t) (heatKernel t x * (-2 * x / (4 * t))) x := by
  unfold heatKernel
  convert (((((hasDerivAt_id' x).pow 2).neg).div_const (4 * t)).exp.const_mul
    (Real.sqrt (4 * Real.pi * t))⁻¹) using 1
  all_goals try rfl
  simp only [Pi.neg_apply, Pi.pow_apply]
  ring

end OMA.Aux_mo_443188

open OMA.S_mo_443188 OMA.Aux_mo_443188

theorem OMA.solution : type_of% @OMA.S_mo_443188.main := by
  constructor
  · intro t ht
    have h : 0 < Real.sqrt (4 * Real.pi * t) := by positivity
    unfold heatKernel
    simp_rw [show ∀ x : ℝ, -x ^ 2 / (4 * t) = -(4 * t)⁻¹ * x ^ 2 from
      fun x => by ring]
    rw [MeasureTheory.integral_const_mul, integral_gaussian, div_inv_eq_mul,
      show Real.pi * (4 * t) = 4 * Real.pi * t by ring, inv_mul_cancel₀ h.ne']
  · intro t ht x
    have hp : 0 < 4 * Real.pi * t := by positivity
    have hs := Real.sqrt_pos.2 hp
    have ha := ((((hasDerivAt_id' t).const_mul (4 * Real.pi)).sqrt hp.ne').inv hs.ne')
    have hb := ((hasDerivAt_const t (-x ^ 2)).div
      ((hasDerivAt_id' t).const_mul 4) (by change 4 * t ≠ 0; positivity)).exp
    have hc := (((hasDerivAt_id' x).const_mul (-2)).div_const (4 * t))
    rw [show (fun y => deriv (heatKernel t) y) =
      fun y => heatKernel t y * (-2 * y / (4 * t)) from
        funext fun y => (spatial t y).deriv]
    refine (ha.mul hb).deriv.trans (Eq.trans ?_ ((spatial t x).mul hc).deriv.symm)
    simp only [Pi.div_apply, Pi.inv_apply, heatKernel]
    field_simp
    rw [Real.sq_sqrt hp.le]
    ring
