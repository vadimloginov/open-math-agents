import OMAStatements.S_mo_273939
import Mathlib

-- Problem: mo-273939
-- Upstream: https://mathoverflow.net/questions/273939
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open ArithmeticFunction OMA.S_mo_273939

namespace OMA.Aux_mo_273939

lemma splitSum (p e : ℕ) (he : 0 < e) :
    (∑ k ∈ Finset.range (e + 1), p ^ k) =
      (∑ k ∈ Finset.range (e - 1), p ^ k) + p ^ (e - 1) * (p + 1) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.succ_sub_one, pow_succ]
  ring

lemma comparePsi (n : ℕ) (hn : n ≠ 0) :
    dedekindPsi n ≤ sigma 1 n ∧ (dedekindPsi n = sigma 1 n ↔ Squarefree n) := by
  rw [dedekindPsi, if_neg hn, sigma_one_apply, Nat.sum_divisors hn]
  have pos (p : ℕ) (hp : p ∈ n.primeFactors) : 0 < n.factorization p := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
    exact Nat.pos_of_ne_zero hp
  have cmp (p : ℕ) (hp : p ∈ n.primeFactors) :
      p ^ (n.factorization p - 1) * (p + 1) ≤
        ∑ k ∈ Finset.range (n.factorization p + 1), p ^ k := by
    rw [splitSum p _ (pos p hp)]
    exact Nat.le_add_left _ _
  refine ⟨Finset.prod_le_prod (fun _ _ => Nat.zero_le _) cmp, ?_, ?_⟩
  · intro eq
    rw [Nat.squarefree_iff_factorization_le_one hn]
    intro p
    by_contra! h
    have hp : p ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      omega
    apply (ne_of_lt (Finset.prod_lt_prod _ cmp ⟨p, hp, ?_⟩)) eq
    · intro q hq
      have := (Nat.prime_of_mem_primeFactors hq).pos
      positivity
    · rw [splitSum p _ (pos p hp)]
      apply Nat.lt_add_of_pos_left
      exact Finset.sum_pos (fun k _ => pow_pos (Nat.prime_of_mem_primeFactors hp).pos k)
        ⟨0, Finset.mem_range.mpr (by omega)⟩
  · intro hs
    apply Finset.prod_congr rfl
    intro p hp
    have h := hs.natFactorization_le_one p
    rw [splitSum p _ (pos p hp), Nat.sub_eq_zero_of_le h]
    simp

end OMA.Aux_mo_273939

theorem OMA.solution : type_of% @OMA.S_mo_273939.main := by
  refine ⟨?_, ?_, fun n hn => (OMA.Aux_mo_273939.comparePsi n hn).2⟩
  · intro n hn
    rw [dedekindPsi, if_neg hn, Nat.cast_prod]
    have hn' : (n : ℚ) = ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p := by
      exact_mod_cast Nat.prod_primeFactors_pow_factorization hn
    rw [hn', ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hp
    rw [hi, Nat.succ_sub_one]
    push_cast
    rw [pow_succ]
    field_simp
  · intro n
    by_cases hn : n = 0
    · simp [hn, dedekindPsi]
    exact (OMA.Aux_mo_273939.comparePsi n hn).1
