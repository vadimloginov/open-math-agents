import OMAStatements.S_mo_157538
import Mathlib

-- Problem: mo-157538
-- Upstream: https://mathoverflow.net/questions/157538
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_157538
open MeasureTheory Real S_mo_157538

lemma normFactor (n : ℕ) (a : ℝ) (ha : 0 < a) :
    a ^ (-(n : ℝ) / 2) = (√a ^ n)⁻¹ := by
  rw [show -(n : ℝ) / 2 = -(1 / 2 * (n : ℝ)) by ring,
    Real.rpow_neg ha.le, Real.rpow_mul ha.le, Real.rpow_natCast, Real.sqrt_eq_rpow]

lemma plane (n : ℕ) (y : Fin n → ℝ) (d t : ℝ) (ht : 0 < t) :
    planeGaussianFunctional n y d t = exp (-d ^ 2 / (4 * t)) := by
  let f := fun (i : Fin n) (z : ℝ) => exp (-(4 * t)⁻¹ * (z - y i) ^ 2)
  have hf (i : Fin n) : (∫ z, f i z) = √(4 * π * t) := by
    unfold f
    rw [integral_sub_right_eq_self (fun z : ℝ => exp (-(4 * t)⁻¹ * z ^ 2)) (y i),
      integral_gaussian, div_inv_eq_mul]
    congr 1
    ring
  have he (x : Fin n → ℝ) :
      exp (-((∑ i, (x i - y i) ^ 2) + d ^ 2) / (4 * t)) =
        (∏ i, f i (x i)) * exp (-d ^ 2 / (4 * t)) := by
    unfold f
    rw [← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum]
    congr 1
    ring
  unfold planeGaussianFunctional
  simp_rw [he]
  rw [integral_mul_const, integral_fintype_prod_volume_eq_prod (E := fun _ => ℝ) f]
  simp_rw [hf]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, normFactor n _ (by positivity),
    ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

end OMA.Aux_mo_157538

open OMA.Aux_mo_157538 OMA.S_mo_157538 MeasureTheory Real Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_157538.main := by
  refine ⟨plane, ?_, ?_, ?_⟩
  · intro n
    let : Nonempty {t : ℝ // 0 < t} := ⟨⟨1, one_pos⟩⟩
    unfold planeEntropy
    apply ciSup_eq_of_forall_le_of_forall_lt_exists_gt
    · rintro ⟨y, d, t, ht⟩
      rw [plane _ _ _ _ ht, Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    · intro w hw
      refine ⟨(0, 0, ⟨1, one_pos⟩), ?_⟩
      simpa [plane n 0 0 1 one_pos] using hw
  · intro n μ s y t hs ht
    unfold gaussianFunctional dilateMeasure
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
      integral_map (by apply Continuous.aemeasurable; fun_prop) (by apply Continuous.aestronglyMeasurable; fun_prop)]
    have he (x : Fin (n + 1) → ℝ) :
        -(∑ i, (s * x i - s * y i) ^ 2) / (4 * (s ^ 2 * t)) =
        -(∑ i, (x i - y i) ^ 2) / (4 * t) := by
      simp_rw [← mul_sub, mul_pow, ← Finset.mul_sum]
      field_simp
    simp_rw [he]
    rw [normFactor n _ (by positivity), normFactor n _ (by positivity),
      show 4 * π * (s ^ 2 * t) = s ^ 2 * (4 * π * t) by ring,
      Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le, mul_pow, mul_inv,
      ← mul_assoc, mul_right_comm (s ^ n)⁻¹, inv_mul_cancel₀ (by positivity), one_mul]
  · rintro n A hA ⟨R, δ, C, hR, hδ, _, h⟩ x
    apply le_antisymm _ (hA x)
    have lim : Tendsto (fun u : ℝ => √u) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := Set.Ioi (0 : ℝ)) (Real.continuous_sqrt.tendsto 0))
    have small : Tendsto (fun u : ℝ => u * ∑ i, x i ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hi : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using hi.mul_const (∑ i, x i ^ 2)
    apply ge_of_tendsto (show Tendsto (fun u => √u * C) (𝓝[>] 0) (𝓝 0) by
      simpa using lim.mul_const C)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hδ),
      small.eventually (gt_mem_nhds (pow_pos hR 2))] with u hu hd hb
    change 0 < u at hu
    change u < δ at hd
    have hu' := h (-u) (neg_lt_neg hd) (neg_lt_zero.mpr hu) x
    rw [neg_neg] at hu'
    apply (inv_mul_le_iff₀ (Real.sqrt_pos.mpr hu)).mp
    apply hu'
    simpa only [mul_pow, Real.sq_sqrt hu.le, ← Finset.mul_sum] using hb
