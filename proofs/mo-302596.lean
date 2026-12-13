import OMAStatements.S_mo_302596
import Mathlib

-- Problem: mo-302596
-- Upstream: https://mathoverflow.net/questions/302596
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_302596

lemma expand {n : ℕ} (hn : n ≠ 0) {s : Finset ℕ} (hs : n.primeFactors ⊆ s) :
    (∏ p ∈ s, (p : ℝ) ^ n.factorization p) = (n : ℝ) := by
  rw [← Finset.prod_subset hs]
  · exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
  · intro p _ hp
    have hz : n.factorization p = 0 := by
      by_cases h : p.Prime
      · exact Nat.factorization_eq_zero_of_not_dvd fun d => hp (Nat.mem_primeFactors.mpr ⟨h, d, hn⟩)
      · exact Nat.factorization_eq_zero_of_not_prime _ h
    rw [hz, pow_zero]

end OMA.Aux_mo_302596

theorem OMA.solution : type_of% @OMA.S_mo_302596.main := by
  intro x hx
  have hn := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hx)
  have hd := x.den_ne_zero
  have hprod :
      (∏ p ∈ x.num.natAbs.primeFactors ∪ x.den.primeFactors,
        (p : ℝ) ^ (-padicValRat p x)) = (x.den : ℝ) / x.num.natAbs := by
    rw [← OMA.Aux_mo_302596.expand hd (Finset.subset_union_right (s₁ := x.num.natAbs.primeFactors)),
        ← OMA.Aux_mo_302596.expand hn (Finset.subset_union_left (s₂ := x.den.primeFactors)),
        ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have h : p.Prime := (Finset.mem_union.mp hp).elim
      (fun he => (Nat.mem_primeFactors.mp he).1)
      (fun he => (Nat.mem_primeFactors.mp he).1)
    rw [padicValRat, padicValInt, neg_sub, zpow_sub₀ (by exact_mod_cast h.ne_zero),
        zpow_natCast, zpow_natCast, Nat.factorization_def _ h, Nat.factorization_def _ h]
  rw [hprod, Rat.cast_def, abs_div, abs_of_nonneg (Nat.cast_nonneg x.den : (0 : ℝ) ≤ x.den),
      ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  field_simp
