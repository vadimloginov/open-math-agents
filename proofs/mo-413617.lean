import OMAStatements.S_mo_413617
import Mathlib

-- Problem: mo-413617
-- Upstream: https://mathoverflow.net/questions/413617
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_413617
open OMA.S_mo_413617 Finset

lemma lower : 7 / 3 ≤ hurwitz 75 := by
  let s : Finset (ℤ × ℤ × ℤ) := {(1,1,19), (3,3,7), (5,5,5)}
  have sub : s ⊆ reducedForms 75 := by
    intro x hx
    simp [s] at hx
    rw [reducedForms, mem_filter, mem_product, mem_product, mem_Icc, mem_Icc, mem_Icc]
    rcases hx with rfl | rfl | rfl <;> norm_num
  calc
    _ = ∑ x ∈ s, formWeight x := by norm_num [s, formWeight]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (by
      rintro ⟨a,b,c⟩ _ _
      simp only [formWeight]
      split_ifs <;> norm_num)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 5]

omit [CharP K 5] in
lemma powers (hq : Fintype.card K = 25) (i : ℕ) :
    ∑ x : K, x ^ i = if i = 0 then 0 else if 24 ∣ i then -1 else 0 := by
  by_cases hi : i = 0
  · simp [hi]
  let φ : Kˣ ↪ K := ⟨fun x ↦ x, Units.val_injective⟩
  have he : univ.map φ = univ \ {0} := by
    ext x
    simpa only [mem_map, mem_univ, Function.Embedding.coeFn_mk, true_and, mem_sdiff,
      mem_singleton, φ] using! isUnit_iff_ne_zero
  rw [if_neg hi, ← sum_sdiff ({0} : Finset K).subset_univ, sum_singleton, zero_pow hi,
    add_zero, ← he, sum_map]
  simpa only [φ, Function.Embedding.coeFn_mk, hq] using FiniteField.sum_pow_units K i

omit [DecidableEq K] [CharP K 5] in
lemma moment (a b : K) (n : ℕ) :
    ∑ x : K, (x ^ 3 + a * x + b) ^ 2 * x ^ n =
      (∑ x : K, x ^ (6+n)) + 2*a*(∑ x : K, x ^ (4+n)) +
      2*b*(∑ x : K, x ^ (3+n)) + a^2*(∑ x : K, x ^ (2+n)) +
      2*a*b*(∑ x : K, x ^ (1+n)) + b^2*(∑ x : K, x ^ n) := by
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  simp only [pow_add]
  ring

lemma total (hq : Fintype.card K = 25) (a b : K) :
    ∑ x : K, (x ^ 3 + a * x + b) ^ 12 = -(2*a^5*(2*a)) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have e (x : K) : (x ^ 3 + a * x + b) ^ 12 =
      (x ^ 3 + a * x + b) ^ 2 * x ^ 30 +
      2*a^5*((x ^ 3 + a * x + b) ^ 2 * x ^ 20) +
      2*b^5*((x ^ 3 + a * x + b) ^ 2 * x ^ 15) +
      (a^5)^2*((x ^ 3 + a * x + b) ^ 2 * x ^ 10) +
      2*a^5*b^5*((x ^ 3 + a * x + b) ^ 2 * x ^ 5) +
      (b^5)^2*((x ^ 3 + a * x + b) ^ 2 * x ^ 0) := by
    rw [show (12 : ℕ) = 2 + 5 * 2 by decide, pow_add, pow_mul,
      add_pow_char _ _ 5, add_pow_char _ _ 5, mul_pow]
    ring
  simp only [e, sum_add_distrib, ← mul_sum, moment, powers hq]
  norm_num

lemma forced (hq : Fintype.card K = 25) (a b : K) (hp : pointCount a b = 21) :
    a = 0 := by
  have hc : ringChar K ≠ 2 := by rw [ringChar.eq K 5]; decide
  have fiber (z : K) : ((∑ y : K, if y ^ 2 = z then 1 else 0 : ℕ) : K) =
      z ^ 12 + 1 := by
    have t := congrArg (fun n : ℤ => (n : K)) (quadraticChar_card_sqrts hc z)
    simp only [Int.cast_natCast, Int.cast_add, Int.cast_one,
      quadraticChar_eq_pow_of_char_ne_two' hc, hq] at t
    rw [← card_filter]
    rw [show (univ.filter fun y : K => y ^ 2 = z) = {y : K | y ^ 2 = z}.toFinset by ext; simp]
    exact t
  unfold pointCount at hp
  rw [card_filter, Fintype.sum_prod_type] at hp
  have t := congrArg (fun n : ℕ => (n : K)) hp
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_sum (s := univ) (f := fun x : K =>
    ∑ y : K, if y ^ 2 = x ^ 3 + a*x + b then (1 : ℕ) else 0), fiber,
    sum_add_distrib, total hq, sum_const, card_univ, nsmul_eq_mul] at t
  have h5 : (5 : K) = 0 := by simpa using CharP.cast_eq_zero K 5
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have : (1 : K) = 0 := by linear_combination h5 - 2*h
    exact one_ne_zero this
  have hz : 2*a^5*(2*a) = 0 := by
    rw [FiniteField.cast_card_eq_zero] at t
    norm_num at t
    linear_combination -4*h5 - t
  simpa [h2] using hz

lemma upper (hq : Fintype.card K = 25) : equationCount K 21 ≤ 25 := by
  unfold equationCount
  calc
    _ ≤ (univ.image fun b : K => ((0 : K), b)).card := by
      apply card_le_card
      rintro ⟨a,b⟩ hab
      exact mem_image.mpr ⟨b, mem_univ _, Prod.ext (forced hq a b (mem_filter.mp hab).2.2).symm rfl⟩
    _ ≤ 25 := card_image_le.trans (by rw [card_univ, hq])

end OMA.Aux_mo_413617

open OMA.Aux_mo_413617 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_413617.main) := by
  classical
  intro h
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let K := GaloisField 5 2
  let : Fintype K := Fintype.ofFinite K
  have hq : Fintype.card K = 25 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 5 2 (by decide)
  have hn (n : ℕ) (hn : ¬ 5 ∣ n) : (n : K) ≠ 0 := mt (CharP.cast_eq_zero_iff K 5 n).mp hn
  have e := h K (by simpa using hn 2 (by decide)) (by simpa using hn 3 (by decide)) 21
    (by rw [hq]; norm_num)
  rw [hq] at e
  norm_num at e
  have u : (OMA.S_mo_413617.equationCount K 21 : ℚ) ≤ 25 := by exact_mod_cast upper hq
  rw [show (75 : ℤ).toNat = 75 by decide] at e
  linarith [lower]
