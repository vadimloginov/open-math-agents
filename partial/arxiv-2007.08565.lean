import OMAStatements.S_arxiv_2007_08565
import Mathlib
-- ID: arxiv-2007.08565
-- UTC: 2026-12-26T15:56:38Z
-- SHA: 96d8abe07ca187b36bdf89ca449fc6d9ca492f72
-- Model: GPT-6
-- Series composition preserves nonnegative order-two Toeplitz minors.
-- The corresponding induction step for parallel composition remains open.
open Polynomial Finset OMA.S_arxiv_2007_08565
namespace OMA
noncomputable def entry (p : ℕ[X]) (i j : ℕ) := if i ≤ j then p.coeff (j-i) else 0
def Good (p : ℕ[X]) := ∀ i j k l, i ≤ j → k ≤ l →
  entry p i l * entry p j k ≤ entry p i k * entry p j l

theorem partial_1 (p q : ℕ[X]) (i j n : ℕ) (hj : j ≤ n) :
    entry (p*q) i j = ∑ t ∈ range (n+1), entry p i t * entry q t j := by
  by_cases h : i ≤ j
  · rw [entry, if_pos h, coeff_mul, Nat.antidiagonal_eq_map, sum_map]
    let S := (range (j-i+1)).image (fun t => i+t)
    trans ∑ t ∈ S, entry p i t * entry q t j
    · unfold S
      rw [sum_image (add_right_injective i).injOn]
      refine sum_congr rfl ?_
      intro t ht
      simp only [mem_range] at ht
      simp [entry, show i+t ≤ j by omega, show j-(i+t) = j-i-t by omega]
      rfl
    refine sum_subset ?_ ?_
    · intro u hu
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
      simp only [mem_range] at *
      omega
    · intro t ht hno
      by_cases hi : i ≤ t
      · have : ¬ t ≤ j := by
          intro h'
          exact hno (mem_image.mpr ⟨t-i, mem_range.mpr (by omega), by omega⟩)
        simp [entry, this]
      · simp [entry, hi]

  · rw [entry, if_neg h]
    symm
    apply sum_eq_zero
    intro t _
    by_cases hi : i ≤ t
    · simp [entry, show ¬ t ≤ j by omega]
    · simp [entry, hi]

theorem partial_2 (p q : ℕ[X]) (hp : Good p) (hq : Good q) : Good (p*q) := by
  intro i j k l hij hkl
  rw [partial_1 p q i l l le_rfl, partial_1 p q j k l hkl,
    partial_1 p q i k l hkl, partial_1 p q j l l le_rfl]
  simp only [sum_mul, mul_sum]
  suffices aux : ∀ (f g : ℕ → ℕ → ℕ), (∀ a b, f a b + f b a ≤ g a b + g b a) →
      ∑ a ∈ range (l+1), ∑ b ∈ range (l+1), f a b ≤
      ∑ a ∈ range (l+1), ∑ b ∈ range (l+1), g a b by
    apply aux
    intro a b
    rcases le_total a b with h | h
    · nlinarith only [Nat.mul_le_mul_left 1 (hp i j a b hij h),
        mul_nonneg (sub_nonneg.mpr (show (entry p i b : ℤ)*entry p j a ≤
          entry p i a * (entry p j b : ℤ) by exact_mod_cast hp i j a b hij h))
          (sub_nonneg.mpr (show (entry q a l : ℤ)*entry q b k ≤
          entry q a k * (entry q b l : ℤ) by exact_mod_cast hq a b k l h hkl))]
    · have h1 := hp i j b a hij h
      have h2 := hq b a k l h hkl
      obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le h1
      obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le h2
      nlinarith only [congrArg (fun x => x * (entry q b k * entry q a l)) hu,
        congrArg (fun x => x * (entry q b l * entry q a k)) hu,
        congrArg (fun x => u*x) hv, Nat.zero_le (u*v)]
  intro f g h
  have hh := sum_le_sum (s := range (l+1)) fun a _ =>
    sum_le_sum (s := range (l+1)) fun b _ => h a b
  simp only [sum_add_distrib] at hh
  rw [sum_comm (f := fun a b => f b a), sum_comm (f := fun a b => g b a)] at hh
  omega

theorem partial_3 (a b : Network) (ha : Good (complementPolynomial a))
    (hb : Good (complementPolynomial b)) :
    Good (complementPolynomial (.series a b)) := by
  have he : complementPolynomial (.series a b) =
      complementPolynomial a * complementPolynomial b := by
    simp only [complementPolynomial, ratioCounts, finiteRatioCount, seriesCounts]
    ring
  exact he.symm ▸ partial_2 _ _ ha hb

theorem partial_4 (p : ℕ[X]) (h : Good p) (i : ℕ) (hi : 0 < i) :
    p.coeff (i-1) * p.coeff (i+1) ≤ p.coeff i ^ 2 := by
  simpa [entry, hi, pow_two, mul_comm, show 1 ≤ i by omega] using
    h 0 1 i (i+1) (by omega) (by omega)

theorem partial_5 (p : ℕ[X]) (hp : p.natDegree ≤ 1) : Good p := by
  intro i j k l hij hkl
  by_cases h : i = j
  · subst j
    exact le_of_eq (mul_comm _ _)
  by_cases h' : k = l
  · subst k
    exact le_rfl
  by_cases hj : j ≤ k
  · have hh : p.natDegree < l-i := by omega
    simp [entry, coeff_eq_zero_of_natDegree_lt hh]
  · simp [entry, hj]

theorem partial_6
    (step : ∀ a b : Network, Good (complementPolynomial a) →
      Good (complementPolynomial b) → Good (complementPolynomial (.parallel a b))) :
    ∀ G : Network, let p := complementPolynomial G
                   ∀ i : ℕ, 0 < i → i < p.natDegree →
                     p.coeff (i-1) * p.coeff (i+1) ≤ p.coeff i ^ 2 := by
  intro G p i hi hdeg
  apply partial_4 p _ i hi
  change Good (complementPolynomial G)
  clear hdeg p
  induction G with
  | edge =>
    apply partial_5
    simp only [complementPolynomial, ratioCounts, finiteRatioCount, mul_one]
    compute_degree
  | series a b ha hb => exact partial_3 a b ha hb
  | parallel a b ha hb => exact step a b ha hb
end OMA
#print axioms OMA.partial_6
