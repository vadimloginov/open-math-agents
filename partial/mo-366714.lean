import OMAStatements.S_mo_366714
import Mathlib
-- ID: mo-366714
-- UTC: 2026-12-26T14:54:49Z
-- Source: 3d430b1942e3984036638525640b3bb71b72349b
-- Model: GPT-6
-- For arbitrarily large primes any successful denominator must have
-- squarefree part greater than B. Existence of a witness remains open.
open OMA.S_mo_366714

theorem OMA.partial_1 {W : WeierstrassCurve.Affine ℚ} (P : W.Point) (B N : ℕ) :
    ∃ p : ℕ, ∃ hp : p.Prime, N < p ∧
      ∀ n a b : ℕ, d (n • P) = a * b^2 → a ≤ B →
        haveI := Fact.mk hp
        legendreSym p (d (n • P) : ℤ) ≠ -1 := by
  obtain ⟨p,hp,hn,h⟩ := Nat.exists_prime_gt_modEq_one N
    (show 4 * B.factorial ≠ 0 by positivity)
  have := Fact.mk hp
  refine ⟨p,hp,hn,?_⟩
  intro n a b hd ha
  change legendreSym p (d (n • P) : ℤ) ≠ -1
  rw [hd]
  by_cases hz : a = 0
  · simp [hz, legendreSym.at_zero]
  have h4 : p % 4 = 1 := h.of_dvd (dvd_mul_right 4 _)
  have ho : Odd p := Nat.odd_iff.mpr (by omega)
  have hm : p ≡ 1 [MOD 4*a] :=
    h.of_dvd (Nat.mul_dvd_mul_left 4 (Nat.dvd_factorial (by omega) ha))
  have hs : legendreSym p (a : ℤ) = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.mod_right' a ho,
      show p % (4*a) = 1 % (4*a) from hm, Nat.mod_eq_of_lt (by omega : 1 < 4*a), jacobiSym.one_right]
  rw [Nat.cast_mul, legendreSym.mul, hs, one_mul, pow_two, Nat.cast_mul,
    legendreSym.mul]
  nlinarith [sq_nonneg (legendreSym p (b : ℤ))]
