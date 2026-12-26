import OMAStatements.S_mo_21619
import Mathlib

-- ID: mo-21619
-- UTC: 2026-12-26T13:23:58Z
-- Source: 14857f0bfe4d5d7c040603a792dc054519c120e3
-- Model: GPT-6
-- A pole obstruction for all orders. The decision problem for arbitrary RHS remains open.
open OMA.S_mo_21619 Polynomial Filter Topology

theorem OMA.partial_1 (p : Input) (m : ℕ) (hn : p.1 = m + 1)
    (Q : ℂ[X]) (hQ : Q.eval 0 = 1) (hd : 0 < Q.degree)
    (hr : ∀ f z, rhs p f z = -(derivative Q).eval z * (1 + iteratedDeriv m f z)^2) :
    ¬ HasEntireSolution p := by
  rintro ⟨f, hf, he, hi⟩
  let g := fun z : ℂ => 1 + iteratedDeriv m f z
  have g0 : g 0 = 1 := by simp [g, hi m (by omega)]
  have dg : Differentiable ℂ g := (differentiable_const (1 : ℂ)).add
    ((hf.contDiff (n := ⊤)).differentiable_iteratedDeriv m (by simp))
  have hg (z : ℂ) : HasDerivAt g (-(derivative Q).eval z * g z ^ 2) z := by
    have hz := he z
    rw [hn, iteratedDeriv_succ, hr] at hz
    have h := (dg z).hasDerivAt
    simpa [g, deriv_const_add, hz] using h
  obtain ⟨r, hr0, hr'⟩ := Metric.eventually_nhds_iff.mp
    (dg.continuous.continuousAt.eventually_ne (show g 0 ≠ 0 by simp [g0]))
  let F := fun z : ℂ => (g z)⁻¹ - Q.eval z
  have dF (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) r) : HasDerivAt F 0 z := by
    have h := hr' hz
    have hh := ((hg z).inv h).sub (Q.hasDerivAt z)
    rw [neg_mul, neg_neg, mul_div_cancel_right₀ _ (pow_ne_zero 2 h), sub_self] at hh
    exact hh
  have loc : (fun z => g z * Q.eval z) =ᶠ[𝓝 0] fun _ => 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr0] with z hz
    have h := Metric.isOpen_ball.is_const_of_deriv_eq_zero
      (convex_ball (0 : ℂ) r).isPreconnected
      (fun x hx => (dF x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (dF x hx).deriv) hz (Metric.mem_ball_self hr0)
    change (g z)⁻¹ - Q.eval z = (g 0)⁻¹ - Q.eval 0 at h
    rw [g0, hQ, inv_one, sub_self] at h
    exact (by rw [← sub_eq_zero.mp h, mul_inv_cancel₀ (hr' hz)])
  have da : Differentiable ℂ (fun z => g z * Q.eval z) :=
    dg.mul (fun z => (Q.hasDerivAt z).differentiableAt)
  have hall := (da.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq analyticOnNhd_const loc
  obtain ⟨z, hz⟩ := Complex.exists_root hd
  have h := congrFun hall z
  simp [show Q.eval z = 0 from hz] at h
