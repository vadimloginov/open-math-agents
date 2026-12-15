import OMAStatements.S_mo_342611
import Mathlib

-- Problem: mo-342611
-- Upstream: https://mathoverflow.net/questions/342611
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_342611
namespace OMA.Aux_mo_342611

lemma res4 (p : ℕ) (h : isPrimeNat p) :
    (1 - kronNeg4 p) ≡ (p : ℤ) - 1 [ZMOD 4] := by
  have he : p % 2 = 0 → p = 2 := by
    intro e
    have := h.1
    by_contra hn
    exact h.2 2 le_rfl (by omega) e
  unfold Int.ModEq kronNeg4
  split_ifs <;> omega

lemma res3 (p : ℕ) (h : isPrimeNat p) :
    (1 - kronNeg3 p) ≡ -((p : ℤ) - 1) [ZMOD 3] := by
  have he : p % 3 = 0 → p = 3 := by
    intro e
    have := h.1
    by_contra hn
    exact h.2 3 (by decide) (by omega) e
  unfold Int.ModEq kronNeg3
  split_ifs <;> omega

lemma integral (p q : ℕ) (hp : isPrimeNat p) (hq : isPrimeNat q) (hl : p < q) :
    genusNum p q % 12 = 0 := by
  have negq : (1 - kronNeg4 q) ≡ -((q : ℤ) - 1) [ZMOD 4] := by
    have := hp.1
    have ho := hq.2 2 le_rfl (by omega)
    unfold Int.ModEq kronNeg4
    split_ifs <;> omega
  have h4 := (res4 p hp).mul negq
  rw [mul_neg] at h4
  have h3 := (res3 p hp).mul (res3 q hq)
  rw [neg_mul_neg] at h3
  obtain ⟨u, hu⟩ := Int.modEq_iff_dvd.mp h4
  obtain ⟨v, hv⟩ := Int.modEq_iff_dvd.mp h3
  apply Int.emod_eq_zero_of_dvd
  refine ⟨1 + u + v, ?_⟩
  unfold genusNum e2Pair e3Pair
  linear_combination 3 * hu + 4 * hv

lemma bound (x y : ℤ) (hx : -1 ≤ x) (_hx' : x ≤ 1) (hy : -1 ≤ y) (hy' : y ≤ 1) :
    (1-x)*(1-y) ≤ 4 := by
  nlinarith

lemma small (p q : ℕ) (hp : isPrimeNat p) (hq : isPrimeNat q) (hl : p < q)
    (h : genusNum p q = 0) : (p = 2 ∧ q = 3) ∨ (p = 2 ∧ q = 5) ∨ (p = 2 ∧ q = 11) := by
  have h2 : e2Pair p q ≤ 4 := by
    apply bound <;> unfold kronNeg4 <;> split_ifs <;> decide
  have h3 : e3Pair p q ≤ 4 := by
    apply bound <;> unfold kronNeg3 <;> split_ifs <;> decide
  unfold genusNum at h
  have a := hp.1
  have b := hq.1
  have prod : ((p : ℤ)-1)*((q : ℤ)-1) ≤ 16 := by omega
  have qp : (p : ℤ) < q := by omega
  have pl : (2 : ℤ) ≤ p := by omega
  have pu : p ≤ 4 := by
    by_contra! hh
    have : (5 : ℤ) ≤ p := by omega
    nlinarith
  have qu : q ≤ 17 := by
    have := mul_nonneg (show 0 ≤ (p : ℤ)-2 by omega) (show 0 ≤ (q : ℤ)-1 by omega)
    nlinarith
  have odd : q % 2 ≠ 0 := hq.2 2 le_rfl (by omega)
  have pp : p = 2 ∨ p = 3 := by
    have := hp.2 2 le_rfl
    omega
  have qq : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 := by
    have := hq.2 3 (by decide)
    omega
  change genusNum p q = 0 at h
  rcases pp with rfl | rfl <;> rcases qq with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | decide | exact absurd h (by decide) | omega

end OMA.Aux_mo_342611

open OMA.Aux_mo_342611

theorem OMA.solution : type_of% @OMA.S_mo_342611.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨integral, ?_, by decide, by decide, by decide⟩,
    ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro a b x y z
    ext <;> simp only [qMul] <;> ring
  · intro a b x y
    constructor
    · simp [qConj]
    · ext <;> simp only [qMul, qConj] <;> ring
  · intro a b x y
    simp only [qNrd, qMul]
    ring
  · intro p q hp hq hl
    refine ⟨small p q hp hq hl, ?_⟩
    rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> decide
  · intro x y z h
    exact ⟨by nlinarith [sq_nonneg y, sq_nonneg z], by nlinarith [sq_nonneg x, sq_nonneg z],
      by nlinarith [sq_nonneg x, sq_nonneg y]⟩
  · intro x y z h
    exact ⟨by nlinarith [sq_nonneg y, sq_nonneg z], by nlinarith [sq_nonneg x, sq_nonneg z],
      by nlinarith [sq_nonneg x, sq_nonneg y]⟩
  · intro x y z h
    exact ⟨by nlinarith [sq_nonneg y, sq_nonneg z], by nlinarith [sq_nonneg x, sq_nonneg z],
      by nlinarith [sq_nonneg x, sq_nonneg y]⟩
  · intro a b c x y z s t h
    simp only [stereoConic]
    linear_combination (a*s*s+b*t*t)^2 * h
  · intro p
    simp [hypInv, alInv]
  · intro a b c d x y h
    unfold onBielliptic at h
    simp only [onBielliptic, hypInv, alInv]
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination h
    · linear_combination h
    · linear_combination h
    · linear_combination x*x*h
