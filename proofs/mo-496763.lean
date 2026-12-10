import OMAStatements.S_mo_496763
import Mathlib

-- Problem: mo-496763
-- Upstream: https://mathoverflow.net/questions/496763
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_496763

theorem one_d (a b : ℝ → ℝ) (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) (t : ℝ) :
    deriv (deriv (fun x => b x - a x ^ 2 / 2)) t =
      deriv (deriv b) t - (deriv a t ^ 2 + a t * deriv (deriv a) t) := by
  have ha2 : ContDiff ℝ (1 + 1) a := by rw [one_add_one_eq_two]; exact ha
  have hb2 : ContDiff ℝ (1 + 1) b := by rw [one_add_one_eq_two]; exact hb
  have hda : Differentiable ℝ a := (contDiff_succ_iff_deriv.mp ha2).1
  have hdb : Differentiable ℝ b := (contDiff_succ_iff_deriv.mp hb2).1
  have hdda : Differentiable ℝ (deriv a) :=
    (contDiff_succ_iff_deriv.mp ha2).2.2.differentiable (by simp)
  have hddb : Differentiable ℝ (deriv b) :=
    (contDiff_succ_iff_deriv.mp hb2).2.2.differentiable (by simp)
  have h1 : deriv (fun x => b x - a x ^ 2 / 2) = fun x => deriv b x - a x * deriv a x := by
    funext x
    have h := ((hdb x).hasDerivAt.sub (((hda x).hasDerivAt.pow 2).div_const 2)).deriv
    rw [show (fun x => b x - a x ^ 2 / 2) = (b - fun x => (a ^ 2) x / 2) from rfl, h]
    norm_num; ring
  rw [h1]
  have h := ((hddb t).hasDerivAt.sub ((hda t).hasDerivAt.mul (hdda t).hasDerivAt)).deriv
  rw [show (fun x => deriv b x - a x * deriv a x) = (deriv b - a * deriv a) from rfl, h]
  ring

end OMA.Aux_mo_496763

theorem OMA.solution : type_of% @OMA.S_mo_496763.main := by
  intro u v f g hu hv
  refine ⟨hv.sub ((hu.pow 2).div_const 2), ?_⟩
  have key : ∀ p : ℝ × ℝ, OMA.S_mo_496763.lap (fun q => v q - u q ^ 2 / 2) p =
      OMA.S_mo_496763.lap v p - (OMA.S_mo_496763.dx u p ^ 2 + OMA.S_mo_496763.dy u p ^ 2 +
        u p * OMA.S_mo_496763.lap u p) := by
    intro p
    have e1 := OMA.Aux_mo_496763.one_d (fun x => u (x, p.2)) (fun x => v (x, p.2))
      (by fun_prop) (by fun_prop) p.1
    have e2 := OMA.Aux_mo_496763.one_d (fun y => u (p.1, y)) (fun y => v (p.1, y))
      (by fun_prop) (by fun_prop) p.2
    simp only [OMA.S_mo_496763.lap, OMA.S_mo_496763.dx, OMA.S_mo_496763.dy]
    rw [e1, e2]
    ring
  constructor
  · intro h p
    obtain ⟨h1, h2⟩ := h p
    refine ⟨h1, ?_⟩
    rw [key, h1, h2]; ring
  · intro h p
    obtain ⟨h1, h2⟩ := h p
    refine ⟨h1, ?_⟩
    rw [key, h1] at h2
    linarith
