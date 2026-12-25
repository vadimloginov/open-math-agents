import OMAStatements.S_mo_331892
import Mathlib

-- ID: mo-331892
-- UTC: 2026-12-25T16:02:20Z
-- Upstream: b7f7bb6b3c25636d9698b709e1e137d984f198a7
-- Model: GPT-6
-- The missing case is a spectral value with a transcendental component.
open Set MeasureTheory Filter Topology Polynomial OMA.S_mo_331892

set_option maxHeartbeats 800000 in
theorem OMA.partial_1 (r : ℝ) (hr : IsAlgebraic ℚ r) : IsRealPeriod r := by
  classical
  let t := |r|
  have ht : IsAlgebraic ℚ t := by
    rcases le_total 0 r with h|h
    · simpa [t, abs_of_nonneg h] using hr
    · simpa [t, abs_of_nonpos h] using hr.neg
  have hex : ∃ p : ℚ[X], aeval t p = 0 ∧ aeval t (derivative p) < 0 := by
    have hz := minpoly.aeval ℚ t
    have hn := (minpoly.irreducible ht.isIntegral).separable.aeval_derivative_ne_zero hz
    rcases hn.lt_or_gt with h|h
    · exact ⟨_, hz, h⟩
    · exact ⟨-minpoly ℚ t, by simp, by simpa using h⟩
  obtain ⟨p,hp,hd⟩ := hex
  have he := (hasDerivAt_iff_tendsto_slope.mp (p.hasDerivAt_aeval t)).eventually
    (gt_mem_nhds hd)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhdsWithin_iff.mp he
  obtain ⟨a,ha,hat⟩ := exists_rat_btwn (show t - ε < t by linarith)
  obtain ⟨b,htb,hb⟩ := exists_rat_btwn (show t < t + ε by linarith)
  obtain ⟨c,hac,hct⟩ := exists_rat_btwn hat
  have cut (x : ℝ) (hx : (a : ℝ) < x) (hy : x < b) : 0 < aeval x p ↔ x < t := by
    by_cases h : x = t
    · simp [h,hp]
    have hs : slope (fun y : ℝ => aeval y p) t x < 0 :=
      hball ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith, h⟩
    rw [slope_def_field, hp, sub_zero, div_neg_iff] at hs
    rcases hs with hs|hs <;> constructor <;> intro <;> linarith
  let s := univ.pi (fun _ : Fin 1 => Ioo (0 : ℝ) t)
  let Y : MvPolynomial (Fin 1) ℚ := MvPolynomial.X 0
  let D := MvPolynomial.C (σ := Fin 1) (R := ℚ)
  have hsemi : IsRationalSemialgebraic s := by
    refine ⟨2, fun _ => ∅, ![{Y, D c - Y}, {Y, Y - D a, D b - Y, aeval Y p}], ?_⟩
    ext x
    have ev (q : MvPolynomial (Fin 1) ℚ) : polyValue q x = MvPolynomial.aeval x q := rfl
    simp [s, Set.mem_pi, Fin.exists_fin_two, Fin.forall_fin_one, ev, Y, D,
      ← Polynomial.aeval_algHom_apply, sub_pos]
    grind
  let k : ℚ := if 0 ≤ r then 1 else -1
  refine ⟨1,s,D k,1,hsemi, ?_, ?_, ?_⟩
  · simp [polyValue]
  · simp only [polyValue,D,MvPolynomial.eval₂_C,MvPolynomial.eval₂_one,div_one]
    refine integrableOn_const ?_
    simp [s,Real.volume_pi_Ioo]
  · have hvol : (volume s).toReal = t := by
      simpa [s] using Real.volume_pi_Ioo_toReal (a := fun _ : Fin 1 => (0:ℝ))
        (b := fun _ => t) (fun _ => abs_nonneg r)
    simp only [polyValue,D,MvPolynomial.eval₂_C,MvPolynomial.eval₂_one,div_one,
      setIntegral_const,measureReal_def,hvol,smul_eq_mul]
    by_cases h : 0 ≤ r
    · simp [k,t,h,abs_of_nonneg h]
    · simp [k,t,h,abs_of_neg (not_le.mp h)]

open scoped ComplexConjugate

theorem OMA.partial_2 (z : ℂ) (hz : IsAlgebraic ℚ z) : InPeriodField z := by
  have hc : IsAlgebraic ℚ (conj z) :=
    (hz.isIntegral.map (Complex.conjAe.restrictScalars ℚ).toAlgHom).isAlgebraic
  have hi : IsAlgebraic ℚ Complex.I :=
    ⟨X ^ 2 + 1, by intro h; simpa using congrArg (fun p : ℚ[X] => p.eval 0) h,
      by simp [Complex.I_sq]⟩
  have h2 : IsAlgebraic ℚ (2 : ℂ) := by
    simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) 2
  have lift (x : ℝ) (h : IsAlgebraic ℚ (x : ℂ)) : IsRealPeriod x :=
    OMA.partial_1 x ((isAlgebraic_algebraMap_iff (A := ℂ) Complex.ofReal_injective).mp h)
  refine ⟨z,1,⟨lift _ ?_,lift _ ?_⟩,⟨?_,?_⟩,one_ne_zero,(div_one z).symm⟩
  · rw [show (z.re : ℂ) = (z + conj z) / 2 by apply (eq_div_iff two_ne_zero).2; apply Complex.ext <;> simp <;> ring]
    rw [div_eq_mul_inv]
    exact (hz.add hc).mul h2.inv
  · rw [show (z.im : ℂ) = (z - conj z) / (2 * Complex.I) by
          apply (eq_div_iff (by simp)).2; apply Complex.ext <;> simp <;> ring]
    rw [div_eq_mul_inv]
    exact (hz.sub hc).mul (h2.mul hi).inv
  · exact OMA.partial_1 _ (by simpa using (isIntegral_one : IsIntegral ℚ (1 : ℝ)).isAlgebraic)
  · exact OMA.partial_1 _ (by simpa using (isIntegral_zero : IsIntegral ℚ (0 : ℝ)).isAlgebraic)
