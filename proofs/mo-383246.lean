import OMAStatements.S_mo_383246
import Mathlib

-- Problem: mo-383246
-- Upstream: https://mathoverflow.net/questions/383246
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux383246

open MeasureTheory Set OMA.S_mo_383246

/-- radial profile of the density -/
noncomputable def G (R t : ℝ) : ℝ := R / (Real.sqrt (R ^ 2 - t) * (R ^ 2 - t))

theorem density_eq (R x y : ℝ) (hR : 0 < R) (hD : 0 < R ^ 2 - x ^ 2 - y ^ 2) :
    areaDensity R x y = G R (x ^ 2 + y ^ 2) := by
  have hs : 0 < Real.sqrt (R ^ 2 - x ^ 2 - y ^ 2) := Real.sqrt_pos.mpr hD
  have hsq : Real.sqrt (R ^ 2 - x ^ 2 - y ^ 2) ^ 2 = R ^ 2 - x ^ 2 - y ^ 2 := Real.sq_sqrt hD.le
  have h1 : deriv (fun s => hemi R s y) x = (-(2 * x)) / (2 * Real.sqrt (R ^ 2 - x ^ 2 - y ^ 2)) := by
    have h0 : HasDerivAt (fun s : ℝ => R ^ 2 - s ^ 2 - y ^ 2) (-(2 * x)) x := by
      have := ((hasDerivAt_id x).pow 2).const_sub (R ^ 2) |>.sub_const (y ^ 2)
      simpa using this
    exact (h0.sqrt hD.ne').deriv
  have h2 : deriv (fun s => hemi R x s) y = (-(2 * y)) / (2 * Real.sqrt (R ^ 2 - x ^ 2 - y ^ 2)) := by
    have h0 : HasDerivAt (fun s : ℝ => R ^ 2 - x ^ 2 - s ^ 2) (-(2 * y)) y := by
      have := ((hasDerivAt_id y).pow 2).const_sub (R ^ 2 - x ^ 2)
      simpa using this
    exact (h0.sqrt hD.ne').deriv
  unfold areaDensity
  rw [h1, h2]
  have h3 : 1 + (-(2 * x) / (2 * Real.sqrt (R ^ 2 - x ^ 2 - y ^ 2))) ^ 2
      + (-(2 * y) / (2 * Real.sqrt (R ^ 2 - x ^ 2 - y ^ 2))) ^ 2
      = (R / Real.sqrt (R ^ 2 - x ^ 2 - y ^ 2)) ^ 2 := by
    field_simp
    rw [hsq]; ring
  rw [h3, Real.sqrt_sq (div_pos hR hs).le]
  unfold hemi G
  have e : R ^ 2 - (x ^ 2 + y ^ 2) = R ^ 2 - x ^ 2 - y ^ 2 := by ring
  rw [e, hsq]
  field_simp

theorem radial (R ε : ℝ) (hR : 0 < R) (hε : 0 < ε) (hεR : ε < R) :
    ∫ r in {r : ℝ | 0 < r ∧ r ^ 2 < R ^ 2 - ε ^ 2}, r * G R (r ^ 2) = R / ε - 1 := by
  have hρ0 : 0 < R ^ 2 - ε ^ 2 := by nlinarith
  set ρ := Real.sqrt (R ^ 2 - ε ^ 2) with hρ
  have hρpos : 0 < ρ := Real.sqrt_pos.mpr hρ0
  have hρsq : ρ ^ 2 = R ^ 2 - ε ^ 2 := Real.sq_sqrt hρ0.le
  have hset : {r : ℝ | 0 < r ∧ r ^ 2 < R ^ 2 - ε ^ 2} = Ioo 0 ρ := by
    ext r
    simp only [mem_ofPred_eq, mem_Ioo]
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨h0, by nlinarith⟩
    · rintro ⟨h0, h1⟩
      exact ⟨h0, by nlinarith⟩
  rw [hset, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hρpos.le]
  have hpos : ∀ r ∈ uIcc 0 ρ, 0 < R ^ 2 - r ^ 2 := by
    intro r hr
    rw [uIcc_of_le hρpos.le] at hr
    nlinarith [hr.1, hr.2]
  have hderiv : ∀ r ∈ uIcc 0 ρ,
      HasDerivAt (fun r : ℝ => R * (Real.sqrt (R ^ 2 - r ^ 2))⁻¹) (r * G R (r ^ 2)) r := by
    intro r hr
    have hD := hpos r hr
    have hs : 0 < Real.sqrt (R ^ 2 - r ^ 2) := Real.sqrt_pos.mpr hD
    have hsq : Real.sqrt (R ^ 2 - r ^ 2) ^ 2 = R ^ 2 - r ^ 2 := Real.sq_sqrt hD.le
    have h0 : HasDerivAt (fun s : ℝ => R ^ 2 - s ^ 2) (-(2 * r)) r := by
      have := ((hasDerivAt_id r).pow 2).const_sub (R ^ 2)
      simpa using this
    have h1 := ((h0.sqrt hD.ne').inv hs.ne').const_mul R
    have e : r * G R (r ^ 2)
        = R * (-(-(2 * r) / (2 * Real.sqrt (R ^ 2 - r ^ 2))) / Real.sqrt (R ^ 2 - r ^ 2) ^ 2) := by
      unfold G
      rw [hsq]
      field_simp
    rw [e]
    exact h1
  have hcont : ContinuousOn (fun r : ℝ => r * G R (r ^ 2)) (uIcc 0 ρ) := by
    unfold G
    apply ContinuousOn.mul continuousOn_id
    apply ContinuousOn.div continuousOn_const
    · exact ((Real.continuous_sqrt.comp (by fun_prop)).mul (by fun_prop)).continuousOn
    · intro r hr
      have hD := hpos r hr
      exact (mul_pos (Real.sqrt_pos.mpr hD) hD).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have e1 : R ^ 2 - ρ ^ 2 = ε ^ 2 := by rw [hρsq]; ring
  have e2 : R ^ 2 - (0 : ℝ) ^ 2 = R ^ 2 := by ring
  rw [e1, e2, Real.sqrt_sq hε.le, Real.sqrt_sq hR.le]
  field_simp

theorem polar (R ε : ℝ) :
    ∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2 - ε ^ 2}, G R (p.1 ^ 2 + p.2 ^ 2)
      = (∫ r in {r : ℝ | 0 < r ∧ r ^ 2 < R ^ 2 - ε ^ 2}, r * G R (r ^ 2)) * (2 * Real.pi) := by
  have hS : MeasurableSet {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2 - ε ^ 2} :=
    (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet
  have hA : MeasurableSet {r : ℝ | 0 < r ∧ r ^ 2 < R ^ 2 - ε ^ 2} :=
    ((isOpen_lt (f := fun _ : ℝ => (0 : ℝ)) (g := fun r : ℝ => r) (by fun_prop) (by fun_prop)).inter
      (isOpen_lt (f := fun r : ℝ => r ^ 2) (g := fun _ : ℝ => R ^ 2 - ε ^ 2)
        (by fun_prop) (by fun_prop))).measurableSet
  rw [← integral_indicator hS, ← integral_comp_polarCoord_symm,
    ← integral_indicator polarCoord.open_target.measurableSet]
  have key : (polarCoord.target.indicator fun p : ℝ × ℝ =>
      p.1 • {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2 - ε ^ 2}.indicator
        (fun p => G R (p.1 ^ 2 + p.2 ^ 2)) (polarCoord.symm p))
      = fun p : ℝ × ℝ =>
        ({r : ℝ | 0 < r ∧ r ^ 2 < R ^ 2 - ε ^ 2}.indicator (fun r => r * G R (r ^ 2)) p.1)
          * ((Ioo (-Real.pi) Real.pi).indicator (fun _ => (1 : ℝ)) p.2) := by
    funext p
    obtain ⟨r, θ⟩ := p
    have hcs : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      have := Real.sin_sq_add_cos_sq θ
      nlinarith
    simp only [Set.indicator, polarCoord_target, mem_prod, mem_Ioi, mem_Ioo, polarCoord_symm_apply,
      mem_ofPred_eq, hcs, smul_eq_mul]
    by_cases h1 : 0 < r <;> by_cases h2 : -Real.pi < θ ∧ θ < Real.pi <;>
      by_cases h3 : r ^ 2 < R ^ 2 - ε ^ 2 <;> simp [h1, h2, h3]
  rw [key, Measure.volume_eq_prod, integral_prod_mul, integral_indicator hA,
    integral_indicator measurableSet_Ioo]
  congr 1
  simp [Real.pi_pos.le]
  ring

end OMA.Aux383246

theorem OMA.solution : type_of% @OMA.S_mo_383246.main := by
  intro R ε hR hε hεR
  have hS : MeasurableSet {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2 - ε ^ 2} :=
    (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet
  rw [MeasureTheory.setIntegral_congr_fun (g := fun p : ℝ × ℝ => OMA.Aux383246.G R (p.1 ^ 2 + p.2 ^ 2)) hS,
    OMA.Aux383246.polar, OMA.Aux383246.radial R ε hR hε hεR]
  · field_simp
    ring
  · intro p hp
    simp only [Set.mem_ofPred_eq] at hp
    exact OMA.Aux383246.density_eq R p.1 p.2 hR (by nlinarith [sq_nonneg ε, hε])
