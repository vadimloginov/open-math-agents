import OMAStatements.S_mo_313080
import Mathlib

-- Problem: mo-313080
-- Upstream: https://mathoverflow.net/questions/313080
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory OMA.S_mo_313080

namespace OMA.Aux_mo_313080

theorem parts {U f g : ℝ → ℝ} (hU : ContDiff ℝ 1 U) (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport f) :
    (∫ x, langevinGen U f x * g x * Real.exp (-U x)) =
      -(∫ x, deriv f x * deriv g x * Real.exp (-U x)) := by
  let v := deriv f * (fun x => Real.exp (-U x))
  have hd : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hv : ContDiff ℝ 1 v := hd.mul hU.neg.exp
  have hs : HasCompactSupport v := hc.deriv.mul_right
  have he (x : ℝ) : deriv v x = langevinGen U f x * Real.exp (-U x) := by
    have hu := ((hU.differentiable one_ne_zero x).hasDerivAt.neg).exp
    have hh := ((hd.differentiable one_ne_zero x).hasDerivAt.mul hu).deriv
    simp only [Pi.neg_apply] at hh
    unfold v langevinGen
    rw [hh]
    ring
  have hi := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := g) (v := v) (u' := deriv g) (v' := deriv v)
    (fun x _ => (hg.differentiable one_ne_zero x).hasDerivAt)
    (fun x _ => (hv.differentiable one_ne_zero x).hasDerivAt)
    ((hg.continuous.mul hv.continuous_deriv_one).integrable_of_hasCompactSupport
      hs.deriv.mul_left)
    ((hg.continuous_deriv_one.mul hv.continuous).integrable_of_hasCompactSupport hs.mul_left)
    ((hg.continuous.mul hv.continuous).integrable_of_hasCompactSupport hs.mul_left)
  simpa only [he, v, Pi.mul_apply, mul_assoc, mul_comm, mul_left_comm] using hi

end OMA.Aux_mo_313080

theorem OMA.solution : type_of% @OMA.S_mo_313080.main := by
  intro U f g hU hf hg hcf hcg
  have h := OMA.Aux_mo_313080.parts hU hf (hg.of_le (by norm_num)) hcf
  refine ⟨h, h.trans ?_, ?_⟩
  · simpa only [mul_assoc, mul_comm, mul_left_comm] using
      (OMA.Aux_mo_313080.parts hU hg (hf.of_le (by norm_num)) hcg).symm
  · simpa using OMA.Aux_mo_313080.parts hU hf
      (g := fun _ => 1) contDiff_const hcf
