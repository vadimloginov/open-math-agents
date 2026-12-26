import OMAStatements.S_arxiv_1804_09847
import Mathlib
-- ID: arxiv-1804.09847
-- UTC: 2026-12-26T09:42:16Z
-- SHA: ac67e4484ec9e5058146e3ed77a4cf481a45ebb6
-- Model: GPT-6
-- The absolute bound loses cancellation. The sharp logarithmic maximum
-- and reciprocal logarithmic minimum still need matching estimates.
open OMA.S_arxiv_1804_09847 Polynomial
open scoped Classical

theorem OMA.partial_1 {K : Type} [Field K] [Fintype K] (D : K[X]) :
    |L1 D| ≤ (D.natDegree : ℝ) := by
  have hchi (f : K[X]) : |(chi D f : ℝ)| ≤ 1 := by
    unfold chi
    generalize UniqueFactorizationMonoid.normalizedFactors f = s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons P s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Int.cast_mul, abs_mul]
      have hp : |(residueSymbol D P : ℝ)| ≤ 1 := by
        unfold residueSymbol
        split_ifs <;> norm_num
      exact mul_le_one₀ hp (abs_nonneg _) ih
  unfold L1
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _k ∈ Finset.range D.natDegree, (1 : ℝ) := by
      refine Finset.sum_le_sum fun k _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hc : (monicOfDegree K k).card ≤ (Fintype.card K) ^ k := by
        unfold monicOfDegree
        exact Finset.card_image_le.trans (by simp)
      have hq : 0 < (Fintype.card K : ℝ) ^ k := by positivity
      calc
        _ ≤ ∑ _f ∈ monicOfDegree K k, 1 / (Fintype.card K : ℝ) ^ k := by
          refine Finset.sum_le_sum fun f _ => ?_
          rw [abs_div, abs_of_pos hq]
          exact div_le_div_of_nonneg_right (hchi f) hq.le
        _ ≤ 1 := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, div_le_iff₀ hq, one_mul]
          exact_mod_cast hc
    _ = _ := by simp

#print axioms OMA.partial_1
