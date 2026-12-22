import OMAStatements.S_mo_104623
import Mathlib
-- ID: mo-104623
-- UTC: 2026-12-22T10:40:17Z
-- Source: 2d2136a0c8c5ca341c4ead3bc27a61270b8abddb
-- Model: GPT-6
-- Constant scaling preserves Ricci, so it cannot produce a second normalized
-- metric at a nonzero coefficient. A pair with unequal volumes is still needed.
open OMA.S_mo_104623
open scoped Manifold ContDiff

theorem OMA.partial_1 {n : ℕ} (G : MetricCoefficients n) (c : ℝ) (hc : c ≠ 0) :
    ricci (c • G) = ricci G := by
  let := invertibleOfNonzero hc
  have inv (A : Matrix (Fin n) (Fin n) ℝ) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
    by_cases h : IsUnit A.det
    · rw [Matrix.inv_smul A c h, invOf_eq_inv]
    · have h' : ¬ IsUnit (c • A).det := by
        rw [Matrix.det_smul, (show A.det = 0 by simpa [isUnit_iff_ne_zero] using h), mul_zero]
        simp
      rw [Matrix.nonsing_inv_apply_not_isUnit _ h',
        Matrix.nonsing_inv_apply_not_isUnit _ h, smul_zero]
  have der (i j k : Fin n) (z : Coordinates n) :
      coordinateDerivative i (fun y => (c • G) y j k) z =
        c * coordinateDerivative i (fun y => G y j k) z := by
    change fderiv ℝ (c • (fun y => G y j k)) z _ = _
    rw [fderiv_const_smul_of_invertible]
    rfl
  have ch : christoffel (c • G) = christoffel G := by
    funext z a i j
    unfold christoffel
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    rw [der, der, der, ← mul_add, ← mul_sub, Pi.smul_apply, inv, Matrix.smul_apply,
      smul_eq_mul, mul_mul_mul_comm, inv_mul_cancel₀ hc, one_mul]
  unfold ricci curvature
  rw [ch]

theorem OMA.partial_2 {n : ℕ} (hn : 2 ≤ n) {M : Type} [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]
    (g g' : SmoothMetric n M) (h : IsNegEinsteinNormalized g)
    (h' : IsNegEinsteinNormalized g') (p : M) (i j : Fin n)
    (hij : chartMetric g p (chartAt (Coordinates n) p p) i j ≠ 0)
    (c : ℝ) (hc : c ≠ 0) (hs : chartMetric g' p = c • chartMetric g p) : c = 1 := by
  have e := h' p i j
  rw [hs, OMA.partial_1 _ c hc, h p i j, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul] at e
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact (mul_right_cancel₀ hij (show c * _ = 1 * _ by
    rw [one_mul]
    exact (mul_left_cancel₀ (by linarith : -((n : ℝ) - 1) ≠ 0) e).symm))

#print axioms OMA.partial_2
#print axioms OMA.partial_1
