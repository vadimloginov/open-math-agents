import OMAStatements.S_mo_414368
import Mathlib
-- ID: mo-414368
-- UTC: 2026-12-23T15:35:25Z
-- SHA: 9cccec1f64a3c91ffd7012ca7795a85b8974d6ad
-- Model: GPT-6
-- Local energy estimate. Missing: higher regularity and a local positive lower bound for u.
open MeasureTheory OMA.S_mo_414368
open scoped ContDiff
set_option maxHeartbeats 1000000 in
theorem OMA.partial_1 {n : ℕ} {Ω : Set (Space n)}
    {u v : Space n → ℝ} {du dv : Space n → Fin n → ℝ} {trW : Space n → ℝ}
    (hn : 3 ≤ n) (ho : IsBoundedSmoothDomain n Ω)
    (h : IsWeakCoupledSol n Ω u v du dv trW)
    (g : Space n → ℝ) (hg : ContDiff ℝ ∞ g) :
    let N := 2 * (n : ℝ) / ((n : ℝ) - 2)
    let a := N / 2 + 1
    let w := fun x => u x ^ a
    let d := fun x i => a * u x ^ (N / 2) * du x i
    (∫ x in Ω, ((∑ i, (d x i)^2) + a^2 * (w x)^2) * (g x)^2) ≤
      a^2 * (∫ x in Ω, (∑ i, (dv x i)^2) * (g x)^2) +
      (∫ x in Ω, (w x)^2 * ∑ i, (a * pderiv i g x)^2) := by
  intro N a w d
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hN : 2 ≤ N := by
    unfold N
    rw [le_div_iff₀ (by linarith : 0 < (n : ℝ) - 2)]
    linarith
  have ha : 0 < a := by unfold a; linarith
  rcases h with ⟨hu, _, hw, hd, _, _, _, _, _, eq, _⟩
  let μ := volume.restrict Ω
  have prod {f k : Space n → ℝ} (hf : MemLp f 2 μ) (hk : MemLp k 2 μ)
      {b : Space n → ℝ} (hb : Continuous b) :
      Integrable (fun x => f x * k x * b x) μ :=
    IntegrableOn.mul_continuousOn_of_subset (hf.integrable_mul hk) hb.continuousOn
      ho.1.measurableSet ho.2.2.1.isCompact_closure subset_closure
  have dg (i : Fin n) : Continuous (pderiv i g) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have gg := hg.continuous.pow 2
  have hww : Integrable (fun x => (w x)^2 * (g x)^2) μ := by
    simpa only [sq, Pi.mul_apply] using! prod hw hw gg
  have hdg : Integrable (fun x => ∑ i, (d x i)^2 * (g x)^2) μ := by
    apply integrable_finsetSum
    intro i _
    simpa only [sq, Pi.mul_apply] using! prod (hd i) (hd i) gg
  have herr : Integrable (fun x => (w x)^2 * ∑ i, (a * pderiv i g x)^2) μ := by
    simpa only [sq, Pi.mul_apply] using! prod hw hw (continuous_finsetSum Finset.univ
      (fun i _ => (continuous_const.mul (dg i) : Continuous (fun x => a * pderiv i g x)).pow 2))
  let F := fun x => (∑ i, (2*a*(w x*d x i*(g x*pderiv i g x)) +
    (N+1)*((d x i)^2*(g x)^2))) + a^2*((w x)^2*(g x)^2)
  have hF : Integrable F μ := by
    refine Integrable.add ?_ (hww.const_mul _)
    apply integrable_finsetSum
    intro i _
    refine Integrable.add ((prod hw (hd i) (hg.continuous.mul (dg i))).const_mul _) ?_
    simpa only [sq, Pi.mul_apply] using! (prod (hd i) (hd i) gg).const_mul (N+1)
  have he : (∫ x in Ω, F x) = a^2 * (∫ x in Ω, (∑ i, (dv x i)^2) * (g x)^2) := by
    simp only [sq (g _)]
    change _ = a^2 * (∫ x in Ω, (∑ i, (dv x i)^2) * (g*g) x)
    rw [← eq (g*g) (hg.mul hg), ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    have hh := hg.differentiable (by simp) x
    have h1 : w x * u x ^ (N/2) = u x ^ (N+1) := by
      unfold w a
      rw [← Real.rpow_add hx.1]; congr 1; ring
    have h2 : (u x ^ (N/2))^2 = u x ^ N := by
      rw [sq, ← Real.rpow_add hx.1]; congr 1; ring
    have h3 : (w x)^2 = u x ^ (N+2) := by
      unfold w a
      rw [sq, ← Real.rpow_add hx.1]; congr 1; ring
    change F x = a^2 * ((∑ i, (u x ^ (N+1)*du x i*pderiv i (g*g) x +
      (N+1)*u x ^ N*(du x i)^2*(g*g) x)) + u x ^ (N+2)*(g*g) x)
    unfold F
    rw [mul_add (a^2), Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      rw [← h1, ← h2]
      simp only [d, pderiv, fderiv_mul hh hh, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul, Pi.mul_apply]
      ring
    · rw [h3, Pi.mul_apply]; ring
  rw [← he, ← integral_add hF herr]
  refine integral_mono ?hi (hF.add herr) ?pt
  case pt =>
    intro x
    simp only [F, Pi.add_apply, add_mul, Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
    rw [add_right_comm, ← Finset.sum_add_distrib]
    apply add_le_add_left
    apply Finset.sum_le_sum
    intro i _
    nlinarith [sq_nonneg (d x i * g x + w x * a * pderiv i g x),
      mul_nonneg (sub_nonneg.mpr (show 1 ≤ N from by linarith)) (sq_nonneg (d x i * g x))]
  case hi => simpa only [Pi.add_def, add_mul, Finset.sum_mul, mul_assoc] using! hdg.add (hww.const_mul (a^2))
#print axioms OMA.partial_1
