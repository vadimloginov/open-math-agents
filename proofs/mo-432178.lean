import OMAStatements.S_mo_432178
import Mathlib

-- Problem: mo-432178
-- Upstream: https://mathoverflow.net/questions/432178
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux432178

open Filter Topology

theorem aux (lh lf lc : ℝ) (_hlh : 0 < lh) (hlf : 0 < lf) (hlc : 0 < lc)
    (f h : ℝ → ℝ) (C K : ℝ) (hK : K ≠ 0)
    (H1 : ∀ᶠ r : ℝ in atTop,
      -deriv (deriv h) r - deriv h r / r + lc * h r * (f r ^ 2 - 1) + 4 * lh * h r ^ 3 = 0)
    (H2 : ∀ᶠ r : ℝ in atTop,
      -deriv (deriv f) r - deriv f r / r + f r / r ^ 2
        + f r * (-lf + 2 * lc * h r ^ 2) + lf * f r ^ 3 = 0)
    (h0 : Tendsto (fun r : ℝ => r * h r) atTop (𝓝 K))
    (h1 : Tendsto (fun r : ℝ => r ^ 2 * deriv h r) atTop (𝓝 (-K)))
    (h2 : Tendsto (fun r : ℝ => r ^ 3 * deriv (deriv h) r) atTop (𝓝 (2 * K)))
    (f0 : Tendsto (fun r : ℝ => r ^ 2 * (f r - 1)) atTop (𝓝 (-C)))
    (f1 : Tendsto (fun r : ℝ => r ^ 3 * deriv f r) atTop (𝓝 (2 * C)))
    (f2 : Tendsto (fun r : ℝ => r ^ 4 * deriv (deriv f) r) atTop (𝓝 (-6 * C))) :
    lc ^ 2 < 2 * lh * lf ∧
      K ^ 2 = (lf + lc) / (2 * (2 * lh * lf - lc ^ 2)) ∧
      C = (2 * lh + lc) / (2 * (2 * lh * lf - lc ^ 2)) := by
  have inv2 : Tendsto (fun r : ℝ => (r ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num))
  have hpos : ∀ᶠ r : ℝ in atTop, 0 < r := eventually_gt_atTop 0
  -- f → 1
  have hf : Tendsto f atTop (𝓝 1) := by
    have t : Tendsto (fun r : ℝ => r ^ 2 * (f r - 1) * (r ^ 2)⁻¹ + 1) atTop (𝓝 (-C * 0 + 1)) :=
      (f0.mul inv2).add_const 1
    have t' : Tendsto (fun r : ℝ => r ^ 2 * (f r - 1) * (r ^ 2)⁻¹ + 1) atTop (𝓝 1) := by
      simpa using t
    refine t'.congr' ?_
    filter_upwards [hpos] with r hr
    have : r ≠ 0 := hr.ne'
    field_simp
    ring
  -- first equation
  have E1 : -(2 * K) - (-K) + lc * K * (-C * (1 + 1)) + 4 * lh * K ^ 3 = 0 := by
    have t : Tendsto (fun r : ℝ => -(r ^ 3 * deriv (deriv h) r) - (r ^ 2 * deriv h r)
        + lc * (r * h r) * (r ^ 2 * (f r - 1) * (f r + 1)) + 4 * lh * (r * h r) ^ 3) atTop
        (𝓝 (-(2 * K) - (-K) + lc * K * (-C * (1 + 1)) + 4 * lh * K ^ 3)) :=
      (((h2.neg.sub h1).add ((h0.const_mul lc).mul (f0.mul (hf.add_const 1))))).add
        ((h0.pow 3).const_mul (4 * lh))
    refine tendsto_nhds_unique t (tendsto_const_nhds.congr' ?_)
    filter_upwards [hpos, H1] with r hr e
    have hr0 : r ≠ 0 := hr.ne'
    have : -(r ^ 3 * deriv (deriv h) r) - (r ^ 2 * deriv h r)
        + lc * (r * h r) * (r ^ 2 * (f r - 1) * (f r + 1)) + 4 * lh * (r * h r) ^ 3
        = r ^ 3 * (-deriv (deriv h) r - deriv h r / r + lc * h r * (f r ^ 2 - 1)
          + 4 * lh * h r ^ 3) := by
      field_simp
      ring
    rw [this, e, mul_zero]
  -- second equation
  have E2 : -(-6 * C * 0) - (2 * C * 0) + 1 + 1 * (lf * (-C * (1 + 1)) + 2 * lc * K ^ 2) = 0 := by
    have t : Tendsto (fun r : ℝ => -(r ^ 4 * deriv (deriv f) r * (r ^ 2)⁻¹)
        - (r ^ 3 * deriv f r * (r ^ 2)⁻¹) + f r
        + f r * (lf * (r ^ 2 * (f r - 1) * (f r + 1)) + 2 * lc * (r * h r) ^ 2)) atTop
        (𝓝 (-(-6 * C * 0) - (2 * C * 0) + 1 + 1 * (lf * (-C * (1 + 1)) + 2 * lc * K ^ 2))) :=
      ((((f2.mul inv2).neg.sub (f1.mul inv2)).add hf)).add
        (hf.mul (((f0.mul (hf.add_const 1)).const_mul lf).add ((h0.pow 2).const_mul (2 * lc))))
    refine tendsto_nhds_unique t (tendsto_const_nhds.congr' ?_)
    filter_upwards [hpos, H2] with r hr e
    have hr0 : r ≠ 0 := hr.ne'
    have : -(r ^ 4 * deriv (deriv f) r * (r ^ 2)⁻¹)
        - (r ^ 3 * deriv f r * (r ^ 2)⁻¹) + f r
        + f r * (lf * (r ^ 2 * (f r - 1) * (f r + 1)) + 2 * lc * (r * h r) ^ 2)
        = r ^ 2 * (-deriv (deriv f) r - deriv f r / r + f r / r ^ 2
        + f r * (-lf + 2 * lc * h r ^ 2) + lf * f r ^ 3) := by
      field_simp
      ring
    rw [this, e, mul_zero]
  have e1 : 4 * lh * K ^ 2 - 2 * lc * C = 1 := by
    have : K * (4 * lh * K ^ 2 - 2 * lc * C - 1) = 0 := by linear_combination E1
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hK
    · linarith
  have e2 : 1 - 2 * lf * C + 2 * lc * K ^ 2 = 0 := by linear_combination E2
  have kD : K ^ 2 * (2 * (2 * lh * lf - lc ^ 2)) = lf + lc := by
    linear_combination lf * e1 - lc * e2
  have cD : C * (2 * (2 * lh * lf - lc ^ 2)) = 2 * lh + lc := by
    linear_combination lc * e1 - 2 * lh * e2
  have K2 : 0 < K ^ 2 := by positivity
  have D : 0 < 2 * lh * lf - lc ^ 2 := by
    by_contra hD
    push Not at hD
    nlinarith
  refine ⟨by linarith, ?_, ?_⟩
  · rw [eq_div_iff (by positivity)]; exact kD
  · rw [eq_div_iff (by positivity)]; exact cD

end OMA.Aux432178

theorem OMA.solution : type_of% @OMA.S_mo_432178.main := by
  intro lh lf lc hlh hlf hlc f h C K hK H1 H2 h0 h1 h2 f0 f1 f2
  exact OMA.Aux432178.aux lh lf lc hlh hlf hlc f h C K hK H1 H2 h0 h1 h2 f0 f1 f2
