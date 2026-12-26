import OMAStatements.S_mo_19605
import Mathlib
-- ID: mo-19605
-- UTC: 2026-12-26T10:15:35Z
-- SHA: 3712a2e44f53f031dec46cd9fd199d661ca4bcd8
-- Model: GPT-6
-- A bounded orbit has uniformly bounded tangent slopes. It remains to
-- decide whether such a rational non-torsion orbit can exist.
open OMA.S_mo_19605 WeierstrassCurve.Affine

theorem OMA.partial_1 {A B : ℚ} (P : (ecurve A B).toAffine.Point)
    (hp : ¬ IsOfFinAddOrder P) (hb : DoublingBounded P) :
    ∃ C : ℚ, ∀ n : ℕ, ∀ (x y : ℚ) (h : (ecurve A B).toAffine.Nonsingular x y),
      (2 ^ n : ℕ) • P = Point.some x y h →
      y ≠ 0 ∧ ((3*x^2 + A)/(2*y))^2 ≤ C := by
  obtain ⟨M, hm⟩ := hb
  refine ⟨3*M, ?_⟩
  intro n x y h he
  have hd : (2 ^ (n+1) : ℕ) • P = Point.some x y h + Point.some x y h := by
    rw [pow_succ, mul_comm, mul_smul, two_smul, he]
  have hy : y ≠ (ecurve A B).toAffine.negY x y := by
    intro ht
    apply hp
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨2^(n+1), by positivity, hd.trans (Point.add_self_of_Y_eq ht)⟩
  rw [Point.add_of_Y_ne hy] at hd
  have hu := (le_abs_self _).trans (hm (n+1) _ _ _ hd).1
  have hx := (le_abs_self _).trans (hm n x y h he).1
  rw [addX, slope_of_Y_ne rfl hy] at hu
  simp [ecurve, negY, WeierstrassCurve.toAffine] at hu hy
  constructor
  · intro hz
    exact hy (by simp [hz])
  · rw [two_mul]
    linarith
