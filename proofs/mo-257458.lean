import OMAStatements.S_mo_257458
import Mathlib

-- Problem: mo-257458
-- Upstream: https://mathoverflow.net/questions/257458
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


open LaurentPolynomial OMA.S_mo_257458

namespace OMA.Aux_mo_257458

variable {i j : ℤ}

lemma cut (p : ℤ[T;T⁻¹]) (n : ℤ) :
    (degTrunc i j p).coeff n = if i ≤ n ∧ n ≤ j then p.coeff n else 0 := by
  unfold degTrunc
  simp_rw [← single_eq_C_mul_T]
  simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single]
  rw [Finset.sum_apply']
  simp [Finsupp.single_apply, Finsupp.mem_support_iff]
  split_ifs <;> grind

lemma fixed {p : ℤ[T;T⁻¹]} (hp : InRange i j p) : degTrunc i j p = p := by
  apply LaurentPolynomial.ext
  intro n
  rw [cut]
  split
  · rfl
  · exact (not_ne_iff.mp (mt (hp n) ‹_›)).symm

lemma power {n : ℤ} (h : i ≤ n ∧ n ≤ j) : InRange i j (T n) := by
  intro m hm
  by_cases e : n = m
  · exact e ▸ h
  · simp [e] at hm

lemma absorb (h : (i = 0 ∧ 0 ≤ j) ∨ (i ≤ 0 ∧ j = 0))
    (p q : ℤ[T;T⁻¹]) (hq : InRange i j q)
    (hp : ∀ n, p.coeff n ≠ 0 → (0 ≤ i → 0 ≤ n) ∧ (j ≤ 0 → n ≤ 0)) :
    degTrunc i j (degTrunc i j p * q) = degTrunc i j (p * q) := by
  apply LaurentPolynomial.ext
  intro n
  rw [cut, cut]
  split
  · symm
    by_contra hn
    have hn' : n ∈ ((p - degTrunc i j p) * q).coeff.support := by
      simpa [sub_mul, sub_ne_zero] using hn
    obtain ⟨x, hx, y, hy, he⟩ := Finset.mem_add.mp
      (AddMonoidAlgebra.support_coeff_mul_subset _ _ hn')
    have hy' := hq y (Finsupp.mem_support_iff.mp hy)
    simp [cut] at hx
    split_ifs at hx
    · simp at hx
    · have := hp x (by simpa using hx)
      omega
  · rfl

lemma signs {a b : ℤ[T;T⁻¹]} (ha : InRange i j a) (hb : InRange i j b)
    (n : ℤ) (hn : (a * b).coeff n ≠ 0) :
    (0 ≤ i → 0 ≤ n) ∧ (j ≤ 0 → n ≤ 0) := by
  obtain ⟨x, hx, y, hy, he⟩ := Finset.mem_add.mp
    (AddMonoidAlgebra.support_coeff_mul_subset a b (Finsupp.mem_support_iff.mpr hn))
  have := ha x (Finsupp.mem_support_iff.mp hx)
  have := hb y (Finsupp.mem_support_iff.mp hy)
  omega

end OMA.Aux_mo_257458

open OMA.Aux_mo_257458

theorem OMA.solution : type_of% @OMA.S_mo_257458.main := by
  intro i j hij
  constructor
  · rintro ⟨assoc, u, hu, unit⟩
    have e := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff i)
      (unit (T i) (power ⟨le_rfl, hij⟩))
    change (degTrunc i j (u * T i)).coeff i = (T i : ℤ[T;T⁻¹]).coeff i at e
    rw [cut, if_pos ⟨le_rfl, hij⟩, T_apply, if_pos rfl] at e
    unfold T at e
    rw [AddMonoidAlgebra.coeff_mul_single_apply, add_neg_cancel, mul_one] at e
    have hz := hu 0 (by omega)
    by_contra bad
    have eq := assoc (T (-1)) (T 1) (T j) (power (by omega))
      (power (by omega)) (power (by omega))
    have high : degTrunc i j (T (1 + j)) = 0 := by
      apply LaurentPolynomial.ext
      intro n
      rw [cut, T_apply]
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      split_ifs <;> first | rfl | omega
    unfold truncMul at eq
    rw [← T_add, ← T_add 1 j, high, neg_add_cancel, fixed (power hz),
      T_zero, one_mul, fixed (power ⟨hij, le_rfl⟩), mul_zero] at eq
    have contra := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff j) eq
    simp [cut] at contra
  · intro h
    constructor
    · intro a b c ha hb hc
      unfold truncMul
      rw [absorb h _ _ hc (signs ha hb), mul_comm a (degTrunc _ _ _),
        absorb h _ _ ha (signs hb hc), mul_comm (b * c) a, mul_assoc]
    · refine ⟨T 0, power (by omega), ?_⟩
      intro a ha
      rw [truncMul, T_zero, one_mul, fixed ha]
