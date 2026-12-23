import OMAStatements.S_can_a_polynomial_in_two_variables_represent_exactly_the_posi_p_0074
import Mathlib
-- ID: can-a-polynomial-in-two-variables-represent-exactly-the-posi-p-0074
-- UTC: 2026-12-23T21:18:19Z
-- Source checkout: 2ffe01dbdd51b74d80427ce5e8553bce187f880c
-- Upstream main: 0b2e8dd7868d5befd1438ea8188ab2b82daafa37
-- Model: GPT-6

open MvPolynomial Finset

-- Even covering the nonsquares through 400 forces a small value.
theorem OMA.partial_1 (f : ℤ → ℤ → ℤ)
    (h : ∀ n : ℤ, 0 < n → n ≤ 400 → ¬ IsSquare n →
      ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ f x y = n) :
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ f x y < x^2 + y^2 ∧ f x y < x^2*y^2 := by
  classical
  by_contra! bad
  let box := (Icc (1:ℤ) 14 ×ˢ Icc (1:ℤ) 20) ∪ (Icc (15:ℤ) 20 ×ˢ Icc (1:ℤ) 14)
  have size : box.card ≤ 364 := by
    refine (card_union_le _ _).trans ?_
    rw [card_product, card_product, Int.card_Icc, Int.card_Icc, Int.card_Icc]
    decide
  let sq := (Icc (1:ℤ) 20).image (fun z => z*z)
  have small : sq.card ≤ 20 := by
    refine card_image_le.trans ?_
    rw [Int.card_Icc]
    decide
  have sub : Icc (1:ℤ) 400 ⊆ sq ∪ box.image (fun p => f p.1 p.2) := by
    intro n hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn
    by_cases hs : IsSquare n
    · obtain ⟨z,rfl⟩ := hs
      apply mem_union_left
      refine mem_image.mpr ⟨|z|, mem_Icc.mpr ?_, ?_⟩
      · rcases le_total 0 z with hz | hz
        · rw [abs_of_nonneg hz]
          constructor <;> by_contra! hc <;> nlinarith
        · rw [abs_of_nonpos hz]
          constructor <;> by_contra! hc <;> nlinarith
      · rw [← abs_mul, abs_of_nonneg (mul_self_nonneg z)]
    obtain ⟨x,y,hx,hy,rfl⟩ := h n hl hu hs
    have H : x^2 + y^2 ≤ 400 ∨ x^2*y^2 ≤ 400 := by
      by_cases e : f x y < x^2 + y^2
      · exact .inr ((bad x y hx hy e).trans hu)
      exact .inl ((le_of_not_gt e).trans hu)
    have hx2 : x^2 ≤ 400 := by
      rcases H with H | H
      · nlinarith
      · nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ y^2-1 by nlinarith)]
    have hy2 : y^2 ≤ 400 := by
      rcases H with H | H
      · nlinarith
      · nlinarith [mul_nonneg (sq_nonneg y) (show 0 ≤ x^2-1 by nlinarith)]
    have hxy : x ≤ 14 ∨ y ≤ 14 := by
      by_contra! hc
      have a : 225 ≤ x^2 := by nlinarith [hc.1]
      have b : 225 ≤ y^2 := by nlinarith [hc.2]
      rcases H with H | H <;> nlinarith [mul_le_mul a b (by decide) (sq_nonneg _)]
    apply mem_union_right
    refine mem_image.mpr ⟨(x,y), ?_, rfl⟩
    have X : x ≤ 20 := by nlinarith
    have Y : y ≤ 20 := by nlinarith
    simp only [box, mem_union, mem_product, mem_Icc]
    omega
  have c := (card_le_card sub).trans (card_union_le _ _)
  rw [Int.card_Icc] at c
  have b : (box.image (fun p => f p.1 p.2)).card ≤ 364 := card_image_le.trans size
  omega

-- Thus a polynomial with nonnegative coefficients must be affine in at
-- least one of the variables. Signed coefficients and the affine cases
-- remain open in this argument.
theorem OMA.partial_2 (P : MvPolynomial (Fin 2) ℤ)
    (hp : ∀ d, 0 ≤ coeff d P)
    (h : ∀ n : ℤ, 0 < n → (¬ IsSquare n ↔
      ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ eval ![x,y] P = n)) :
    degreeOf 0 P ≤ 1 ∨ degreeOf 1 P ≤ 1 := by
  classical
  by_contra! high
  simp only [degreeOf_eq_sup, ← not_le] at high
  simp only [Finset.sup_le_iff] at high
  push Not at high
  obtain ⟨⟨a,ha,ha'⟩,b,hb,hb'⟩ := high
  obtain ⟨x,y,hx,hy,h₁,h₂⟩ := OMA.partial_1 (fun x y => eval ![x,y] P)
    (fun n hn _ => (h n hn).mp)
  let t := fun d : Fin 2 →₀ ℕ => coeff d P * (x ^ d 0 * y ^ d 1)
  have he : eval ![x,y] P = ∑ d ∈ P.support, t d := by
    rw [eval_eq]
    apply sum_congr rfl
    intro d _
    have e := Finsupp.prod_fintype d (fun i k => (![x,y] : Fin 2 → ℤ) i ^ k)
      (by simp)
    rw [Fin.prod_univ_two] at e
    unfold Finsupp.prod at e
    rw [e]
    rfl
  change eval ![x,y] P < _ at h₁ h₂
  rw [he] at h₁ h₂
  have pos : ∀ d, 0 ≤ t d := fun d => mul_nonneg (hp d) (by positivity)
  have lower (d) (hd : d ∈ P.support) : x ^ d 0 * y ^ d 1 ≤ t d := by
    have hc := mem_support_iff.mp hd
    exact le_mul_of_one_le_left (by positivity) (show 1 ≤ coeff d P by
      have := hp d
      omega)
  have X : x^2 ≤ x ^ a 0 := pow_le_pow_right₀ hx (by omega)
  have Y : y^2 ≤ y ^ b 1 := pow_le_pow_right₀ hy (by omega)
  by_cases e : a = b
  · subst b
    exact (not_le.mpr h₂) ((mul_le_mul X Y (sq_nonneg _) (by positivity)).trans
      ((lower a ha).trans (single_le_sum (fun d _ => pos d) ha)))
  have sub : ({a,b} : Finset _) ⊆ P.support := insert_subset ha (singleton_subset_iff.mpr hb)
  have hs := sum_le_sum_of_subset_of_nonneg sub (fun d _ _ => pos d)
  rw [sum_pair e] at hs
  have A := (le_mul_of_one_le_right (show 0 ≤ x ^ a 0 by positivity)
    (one_le_pow₀ (show 1 ≤ y from hy) (n := a 1))).trans (lower a ha)
  have B := (le_mul_of_one_le_left (show 0 ≤ y ^ b 1 by positivity)
    (one_le_pow₀ (show 1 ≤ x from hx) (n := b 0))).trans (lower b hb)
  exact (not_le.mpr h₁) ((add_le_add (X.trans A) (Y.trans B)).trans hs)
