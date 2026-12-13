import OMAStatements.S_mo_229385
import Mathlib

-- Problem: mo-229385
-- Upstream: https://mathoverflow.net/questions/229385
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory OMA.S_mo_229385

theorem OMA.solution : type_of% @OMA.S_mo_229385.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro ι inst s scale i k
    constructor
    · unfold sobolevInner
      rw [tsum_eq_single i]
      · by_cases h : i = k <;> simp [waveletBasis, h]
      · intro j hj
        simp [waveletBasis, Pi.single_apply, hj]
    · unfold sobolevInner
      rw [tsum_eq_single i]
      · by_cases h : i = k
        · subst k
          simp only [rescaledWavelet, Pi.smul_apply, smul_eq_mul, waveletBasis,
            Pi.single_eq_same, mul_one]
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          ring_nf
          simp
        · simp [rescaledWavelet, waveletBasis, h]
      · intro j hj
        simp [rescaledWavelet, waveletBasis, Pi.single_apply, hj]
  · intro X ι inst μ s scale c Ψ F hi hn
    have hs (x : X) : 0 ≤ ∑ i ∈ F, (2 : ℝ) ^ (2 * (scale i : ℝ) * s) * (c i * Ψ i x) ^ 2 :=
      Finset.sum_nonneg fun i _ => by positivity
    simp_rw [Real.sq_sqrt (hs _), mul_pow, ← mul_assoc]
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun i h => by rw [integral_const_mul, hn i h, mul_one]
    · exact fun i h => (hi i h).const_mul _
  · intro X ι inst cnt μ s scale c Ψ hm hn
    rw [lintegral_tsum]
    · apply tsum_congr
      intro i
      simp_rw [mul_pow, ← mul_assoc, ENNReal.ofReal_mul (by positivity :
        0 ≤ (2 : ℝ) ^ (2 * (scale i : ℝ) * s) * c i ^ 2)]
      rw [lintegral_const_mul _ (by fun_prop), hn i, mul_one]
    · intro i
      fun_prop
