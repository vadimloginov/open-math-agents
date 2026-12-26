import OMAStatements.S_arxiv_2507_01332
import Mathlib

-- ID: arxiv-2507.01332
-- UTC: 2026-12-26T16:32:13Z
-- SHA: d0038c9e0f5aaa029bd405e8dd27c745d2fb13d8
-- Model: GPT-6
-- Uniqueness on loopless matroids. Existence and the coefficient
-- inequalities and absence of internal zeros for inverse Z remain open here.
open OMA.S_arxiv_2507_01332 Polynomial Matroid

set_option maxHeartbeats 800000 in
theorem OMA.partial_1 {n : ℕ} {P Q : FiniteMatroid n → Polynomial ℤ}
    (hp : IsInverseKLFamily P) (hq : IsInverseKLFamily Q)
    (M : FiniteMatroid n) (hl : M.Loopless) : P M = Q M := by
  classical
  generalize hcard : M.E.toFinset.card = m
  induction m using Nat.strong_induction_on generalizing M with
  | h m ih =>
    obtain ⟨p0, pd, pe⟩ := hp M hl
    obtain ⟨q0, qd, qe⟩ := hq M hl
    by_cases hz : rankNat M = 0
    · rw [p0 hz, q0 hz]
    specialize pd (Nat.pos_of_ne_zero hz)
    specialize qd (Nat.pos_of_ne_zero hz)
    have ht : M.E.toFinset ∈ flats M := by simp [flats]
    rw [← Finset.add_sum_erase _ _ ht] at pe qe
    have hc : M.contract M.E = emptyOn (Fin n) := ground_eq_empty_iff.mp (by simp)
    have he : reverseAt (rankNat (emptyOn (Fin n))) (characteristic (emptyOn (Fin n))) = 1 := by
      have hf : (Finset.univ : Finset (Fin n)).powerset.filter
          (fun A : Finset (Fin n) => (A : Set (Fin n)) ⊆ (emptyOn (Fin n)).E) = {∅} := by
        ext A
        simp
      unfold characteristic
      rw [hf]
      simp [reverseAt, rankNat, eRank_emptyOn]
    simp only [Set.coe_toFinset, restrict_ground_eq_self, hc, he, mul_one] at pe qe
    have hs : ∀ F ∈ (flats M).erase M.E.toFinset,
        P (M.restrict (F : Set (Fin n))) = Q (M.restrict (F : Set (Fin n))) := by
      intro F hF
      obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hF
      have hsub := (Finset.mem_filter.mp hm).2.subset_ground
      have hlt : F.card < m := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨fun x hx => Set.mem_toFinset.mpr (hsub hx), hne⟩)
      apply ih F.card hlt
      · exact loopless_iff_forall_isNonloop.mpr fun x hx =>
          restrict_isNonloop_iff.mpr ⟨loopless_iff_forall_isNonloop.mp hl x (hsub hx), hx⟩
      · apply congrArg Finset.card
        ext x
        exact Set.mem_toFinset
    have diff : reverseAt (rankNat M) (P M) - reverseAt (rankNat M) (Q M) = P M - Q M := by
      apply mul_left_cancel₀ (pow_ne_zero (rankNat M) (neg_ne_zero.mpr (one_ne_zero : (1 : Polynomial ℤ) ≠ 0)))
      rw [mul_sub, pe, qe, mul_sub]
      rw [sub_eq_sub_iff_add_eq_add]
      suffices hh : (∑ F ∈ (flats M).erase M.E.toFinset,
          (-1 : Polynomial ℤ) ^ rankNat (M.restrict F) * P (M.restrict F) *
            reverseAt (rankNat (M.contract F)) (characteristic (M.contract F))) =
          ∑ F ∈ (flats M).erase M.E.toFinset,
          (-1 : Polynomial ℤ) ^ rankNat (M.restrict F) * Q (M.restrict F) *
            reverseAt (rankNat (M.contract F)) (characteristic (M.contract F)) by
        rw [hh]
        abel
      exact Finset.sum_congr rfl fun F hF => by rw [hs F hF]
    have low (p : Polynomial ℤ) (hd : 2 * p.natDegree < rankNat M)
        (i : ℕ) (hi : 2 * i < rankNat M) : (reverseAt (rankNat M) p).coeff i = 0 := by
      rw [reverseAt, finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro j hj
      rw [coeff_C_mul_X_pow]
      split
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
      · rfl
    ext i
    by_cases hi : 2 * i < rankNat M
    · have h := congrArg (fun f : Polynomial ℤ => f.coeff i) diff
      simp only [coeff_sub, low _ pd i hi, low _ qd i hi, sub_self] at h
      exact sub_eq_zero.mp h.symm
    · rw [coeff_eq_zero_of_natDegree_lt (show (P M).natDegree < i by omega),
          coeff_eq_zero_of_natDegree_lt (show (Q M).natDegree < i by omega)]

