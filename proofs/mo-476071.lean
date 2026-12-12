import OMAStatements.S_mo_476071
import Mathlib

-- Problem: mo-476071
-- Upstream: https://mathoverflow.net/questions/476071
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_476071

noncomputable section

abbrev H := lp (fun _ : ℤ => ℂ) 2

def act (e : ℤ ≃ ℤ) (w : ℤ → ℂ) (h : ∀ n, ‖w n‖ = 1) (x : H) : H :=
  ⟨fun n => w n * x (e n), by
    apply memℓp_gen
    simp only [norm_mul, h, one_mul]
    exact (e.summable_iff).mpr ((lp.memℓp x).summable (by norm_num))⟩

def unitaryMap (e : ℤ ≃ ℤ) (w : ℤ → ℂ) (h : ∀ n, ‖w n‖ = 1) : H ≃ₗᵢ[ℂ] H where
  toFun := act e w h
  invFun := act e.symm (fun n => (w (e.symm n))⁻¹) (by intro n; simp [h])
  left_inv x := by
    ext n
    have hn : w (e.symm n) ≠ 0 := norm_ne_zero_iff.mp (by rw [h]; exact one_ne_zero)
    change (w (e.symm n))⁻¹ * (w (e.symm n) * x (e (e.symm n))) = x n
    simp [hn]
  right_inv x := by
    ext n
    have hn : w n ≠ 0 := norm_ne_zero_iff.mp (by rw [h]; exact one_ne_zero)
    change w n * ((w (e.symm (e n)))⁻¹ * x (e.symm (e n))) = x n
    simp [hn]
  map_add' x y := by
    ext n
    exact mul_add (w n) (x (e n)) (y (e n))
  map_smul' c x := by
    ext n
    exact mul_left_comm (w n) c (x (e n))
  norm_map' x := by
    have hp : 0 < (2 : ENNReal).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
    have hn (n : ℤ) : ‖act e w h x n‖ = ‖x (e n)‖ := by
      change ‖w n * x (e n)‖ = _
      rw [norm_mul, h, one_mul]
    congr 1
    refine Eq.trans ?_ (e.tsum_eq (fun n => ‖x n‖ ^ (2 : ENNReal).toReal))
    exact tsum_congr fun n => congrArg (fun r : ℝ => r ^ (2 : ENNReal).toReal) (hn n)

end
end OMA.Aux_mo_476071

open OMA.Aux_mo_476071

theorem OMA.solution : type_of% @OMA.S_mo_476071.main := by
  intro θ
  let z := Complex.exp (2 * Real.pi * Complex.I * θ)
  have hz : ‖z‖ = 1 := by simp [z, Complex.norm_exp]
  have hz' : z ≠ 0 := Complex.exp_ne_zero _
  refine ⟨unitaryMap (Equiv.addRight 1) (fun _ => 1) (by simp),
    unitaryMap (Equiv.refl ℤ) (fun n => z ^ n) (by intro n; simp [norm_zpow, hz]), ?_⟩
  intro x
  ext n
  change 1 * (z ^ (n + 1) * x (n + 1)) = z * (z ^ n * (1 * x (n + 1)))
  rw [zpow_add_one₀ hz']
  ring
