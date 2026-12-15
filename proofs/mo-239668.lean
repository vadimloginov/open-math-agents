import OMAStatements.S_mo_239668
import Mathlib

-- Problem: mo-239668
-- Upstream: https://mathoverflow.net/questions/239668
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_239668
open OMA.S_mo_239668

lemma sum_eq (f : ℕ → ℤ) (n : ℕ) :
    intSum f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [intSum]
  | succ n ih => rw [intSum, ih, Finset.sum_range_succ]

lemma product (f g : ℕ → ℤ) (k : ℕ) :
    polyMulCoeff f g k = PowerSeries.coeff k (PowerSeries.mk f * PowerSeries.mk g) := by
  rw [polyMulCoeff, sum_eq, PowerSeries.coeff_mul]
  simp only [PowerSeries.coeff_mk]
  exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f i * g j) k).symm

lemma replaceCoeff (P Q A R : ℕ → ℤ) (k : ℕ)
    (h : ∀ i, i ≤ k → polyMulCoeff Q A i = P i) :
    polyMulCoeff P R k =
      PowerSeries.coeff k (PowerSeries.mk Q * PowerSeries.mk A * PowerSeries.mk R) := by
  have he : PowerSeries.mk (polyMulCoeff Q A) = PowerSeries.mk Q * PowerSeries.mk A := by
    ext i
    rw [PowerSeries.coeff_mk, product]
  rw [← he, ← product]
  simp only [polyMulCoeff, sum_eq]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← h i (by simp at hi; omega), polyMulCoeff, sum_eq]

lemma high (P Q : ℕ → ℤ) {m n k : ℕ}
    (hp : ∀ i, m < i → P i = 0) (hq : ∀ j, n < j → Q j = 0)
    (hk : m + n < k) : polyMulCoeff P Q k = 0 := by
  rw [polyMulCoeff, sum_eq]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : m < i
  · rw [hp i hi, zero_mul]
  · rw [hq _ (by omega), mul_zero]

end OMA.Aux_mo_239668

open OMA.S_mo_239668 OMA.Aux_mo_239668

theorem OMA.solution : type_of% @OMA.S_mo_239668.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p a b ha hb
    have det (n : ℕ) :
        schneiderP p a b (n + 1) * schneiderQ p a b n -
        schneiderP p a b n * schneiderQ p a b (n + 1) =
        (-1 : ℤ) ^ n * p ^ schneiderValSum b (n + 1) := by
      induction n with
      | zero => simp [schneiderP, schneiderQ, schneiderValSum]
      | succ n ih =>
        rw [schneiderP.eq_3, schneiderQ.eq_3,
          schneiderValSum.eq_2, pow_add, pow_succ (-1 : ℤ)]
        linear_combination -p ^ b (n + 2) * ih
    refine ⟨det, ?_, ?_⟩
    · intro n
      change IsCoprime (schneiderQ p a b n) p
      induction n with
      | zero => rw [schneiderQ]; exact isCoprime_one_left
      | succ n ih =>
        cases n with
        | zero => rw [schneiderQ]; exact ha 1 le_rfl
        | succ n =>
          have hu : IsCoprime (a (n + 2)) p := ha _ (by omega)
          obtain ⟨z, hz⟩ := dvd_pow_self p (show b (n + 2) ≠ 0 by have := hb (n+2) (by omega); omega)
          rw [schneiderQ.eq_3, hz, mul_assoc p, mul_comm p]
          exact (hu.mul_left ih).add_mul_right_left _
    · intro n m h
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      clear h
      induction d using Nat.twoStepInduction with
      | zero => simp
      | one => rw [det]; exact dvd_mul_left _ _
      | more d ih jh =>
        rw [← Nat.add_assoc n d 2, schneiderP.eq_3, schneiderQ.eq_3]
        rw [← Nat.add_assoc] at jh
        convert dvd_add (dvd_mul_of_dvd_right jh (a (n+d+2)))
          (dvd_mul_of_dvd_right ih (p ^ b (n+d+2))) using 1
        · rfl
        ring
  · intro M H r hM _ h
    let : NeZero M := ⟨by omega⟩
    let f : Fin H × Fin H → ZMod M := fun t => (t.2.val : ZMod M) * r - t.1.val
    obtain ⟨u, v, huv, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f
      (by simpa [ZMod.card] using h)
    refine ⟨(u.1.val : ℤ) - v.1.val, (u.2.val : ℤ) - v.2.val, ?_,
      by omega, by omega, by omega, by omega, ?_⟩
    · by_contra! hh
      exact huv (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      unfold f at he
      linear_combination he
  · intro m n A P₁ P₂ Q₁ Q₂ hp₁ hp₂ hq₁ hq₂ h₁ h₂ k
    by_cases hk : k ≤ m + n
    · rw [replaceCoeff P₁ Q₁ A Q₂ k (fun i hi => h₁ i (hi.trans hk)),
          replaceCoeff P₂ Q₂ A Q₁ k (fun i hi => h₂ i (hi.trans hk))]
      congr 1
      ring
    · rw [high _ _ hp₁ hq₂ (by omega), high _ _ hp₂ hq₁ (by omega)]
