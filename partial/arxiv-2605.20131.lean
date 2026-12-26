import OMAStatements.S_arxiv_2605_20131
import Mathlib
-- ID: arxiv-2605.20131
-- UTC: 2026-12-26T10:13:25Z
-- SHA: 3712a2e44f53f031dec46cd9fd199d661ca4bcd8
-- Model: GPT-6
-- Uniqueness for fixed R. Existence, the character expansion and unimodality remain open here.
open OMA.S_arxiv_2605_20131 Polynomial
theorem OMA.partial_1 {n : ℕ} {R K L : PolynomialFamily n}
    (r : RPolynomials R) (h : KLPolynomials R K) (g : KLPolynomials R L) : K = L := by
  classical
  have low (d i : ℕ) (f : Polynomial ℤ) (hf : 2 * f.natDegree < d)
      (hi : 2 * i < d) : (reverseAt d f).coeff i = 0 := by
    unfold reverseAt
    rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : f.natDegree < j
    · simp [coeff_eq_zero_of_natDegree_lt hj]
    · rw [coeff_C_mul_X_pow]
      simp [show i ≠ d - j by omega]
  funext u v
  induction u using WellFounded.induction
      (measure (fun x : Perm n => inversionCount v - inversionCount x)).wf with
  | h u ih =>
    by_cases e : u = v
    · subst u
      rw [h.1, g.1]
    by_cases b : BruhatLE u v
    · obtain ⟨hk, ek⟩ := h.2.2 u v b e
      obtain ⟨hl, el⟩ := g.2.2 u v b e
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), r.1, one_mul] at ek el
      have tail : ∑ z ∈ Finset.univ.erase u, R u z * K z v =
          ∑ z ∈ Finset.univ.erase u, R u z * L z v := by
        apply Finset.sum_congr rfl
        intro z hz
        by_cases c : BruhatLE u z
        · have hz' := (h.2.2 u z c (Ne.symm (Finset.mem_erase.mp hz).1)).1
          rw [ih z (by change inversionCount v - inversionCount z < inversionCount v - inversionCount u; omega)]
        · simp [r.2.1 u z c]
      rw [tail] at ek
      ext i
      by_cases hi : 2 * i < inversionCount v - inversionCount u
      · have a := low _ i _ hk hi
        have b' := low _ i _ hl hi
        rw [ek, coeff_add] at a
        rw [el, coeff_add] at b'
        exact add_right_cancel (a.trans b'.symm)
      · rw [coeff_eq_zero_of_natDegree_lt (show (K u v).natDegree < i by omega),
            coeff_eq_zero_of_natDegree_lt (show (L u v).natDegree < i by omega)]
    · rw [h.2.1 u v b, g.2.1 u v b]
