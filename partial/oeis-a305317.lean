import OMAStatements.S_oeis_a305317
import Mathlib

-- ID: oeis-a305317
-- UTC: 2026-12-22T16:33:02Z
-- Source: 45553e9a863067d66ea3f26d7450def9ddd26bd2
-- Model: GPT-6
-- The argument needs a prime divisor of 3*m-2 larger than both gaps combined.
-- Uniqueness without this restriction remains to be proved.

open OMA.S_oeis_a305317

theorem OMA.partial_1 {m x y u v p : ℕ}
    (h : MarkoffTriple x y m) (g : MarkoffTriple u v m)
    (a : x ≤ y) (c : u ≤ v)
    (hp : p.Prime) (hd : p ∣ 3*m-2) (hl : (y-x)+(v-u) < p) :
    x = u ∧ y = v := by
  obtain ⟨hx, hy, hm, e⟩ := h
  obtain ⟨hu, hv, _, f⟩ := g
  have ht : 2 ≤ 3*m := by omega
  have E : (y-x)^2 + m^2 = (3*m-2)*(x*y) := by
    zify [a, ht] at e ⊢
    linarith
  have F : (v-u)^2 + m^2 = (3*m-2)*(u*v) := by
    zify [c, ht] at f ⊢
    linarith
  have : Fact p.Prime := ⟨hp⟩
  have he := congrArg (Nat.cast : ℕ → ZMod p) E
  have hf := congrArg (Nat.cast : ℕ → ZMod p) F
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, hz, zero_mul] at he hf
  have hs := add_right_cancel (he.trans hf.symm)
  have heq : y-x = v-u := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h1 | h1
    · rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at h1
      exact h1
    · have h2 := eq_neg_iff_add_eq_zero.mp h1
      rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff] at h2
      have := Nat.mod_eq_zero_of_dvd h2
      rw [Nat.mod_eq_of_lt hl] at this
      omega
  rw [heq, F] at E
  have prod := Nat.eq_of_mul_eq_mul_left (show 0 < 3*m-2 by omega) E
  rcases lt_trichotomy x u with h1 | h1 | h1
  · exact False.elim ((Nat.mul_lt_mul_of_lt_of_lt h1 (show y < v by omega)).ne prod.symm)
  · omega
  · exact False.elim ((Nat.mul_lt_mul_of_lt_of_lt h1 (show v < y by omega)).ne prod)

theorem OMA.partial_2 {m x y u v : ℕ}
    (h : MarkoffTriple x y m) (g : MarkoffTriple u v m)
    (a : x ≤ y) (b : y ≤ m) (c : u ≤ v) (d : v ≤ m)
    (hp : (3*m-2).Prime) : x = u ∧ y = v := by
  apply OMA.partial_1 h g a c hp (dvd_refl _)
  have := h.1
  have := g.1
  omega
