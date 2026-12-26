import OMAStatements.S_arxiv_2608_17771
import Mathlib
-- ID: arxiv-2608.17771
-- UTC: 2026-12-26T17:47:54Z
-- SHA: d276b151ea3645ff9d1307ab21ae2de8233a9144
-- Model: GPT-6
-- Sharp upper bound for one equation in codimension one.
-- Attainment and the general bound for systems remain open here.
open OMA.S_arxiv_2608_17771 Finset
theorem OMA.partial_1 (K : Type) [Field K] [Fintype K] (d k : ℕ)
    (f : Fin 1 → MvPolynomial (Fin (k+1)) K) (hf : IsAdmissible d k f) :
    rationalPointCount f ≤ predictedMaximum d (k+1) k 1 (Fintype.card K) := by
  classical
  have h := MvPolynomial.schwartz_zippel_totalDegree (hf.1.ne_zero 0) (univ : Finset K)
  simp only [Fintype.piFinset_univ, card_univ] at h
  have hq : 0 < (Fintype.card K : ℚ≥0) := by positivity
  rw [div_le_div_iff₀ (pow_pos hq _) hq, pow_succ, ← mul_assoc] at h
  have ht := le_of_mul_le_mul_right h hq
  norm_cast at ht
  simpa [rationalPointCount, predictedMaximum, Fin.forall_fin_one] using
    ht.trans (Nat.mul_le_mul_right _ (hf.2.1 0))
