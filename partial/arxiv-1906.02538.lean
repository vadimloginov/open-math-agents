import OMAStatements.S_arxiv_1906_02538
import Mathlib

-- ID: arxiv-1906.02538
-- UTC: 2026-12-26T13:15:10Z
-- Source: 48deac122df5c04d58180afde41bd1920735012f
-- Model: GPT-6
-- The six-term obstruction modulo 8 is described in the LeftToSolve notes.
-- This bounds the search at fixed odd p. A uniform cutoff for p and
-- universality of all the listed forms are still needed.

open OMA.S_arxiv_1906_02538

set_option maxHeartbeats 4000000 in
theorem OMA.partial_1 {p l a b c : ℕ} (hp : Odd p)
    (h : IsUniversal p l a b c) : c ≤ 5 * p + l := by
  let hit := fun A B t : ZMod 8 =>
    t ∈ [0, A, 4*A, B, A+B, 4*A+B, 4*B, A+4*B, 4*A+4*B]
  have miss : ∀ A B L : ZMod 8, ∃ i : Fin 6, ¬ hit A B (L + i.val) := by
    unfold hit
    decide +kernel
  have sq : ∀ u : ZMod 8, u^2 = 0 ∨ u^2 = 1 ∨ u^2 = 4 := by decide
  have mem (A B u v : ZMod 8) : hit A B (A*u^2+B*v^2) := by
    rcases sq u with hu|hu|hu <;> rcases sq v with hv|hv|hv <;>
      simp [hit, hu, hv, mul_comm]
  have pp : (p : ZMod 8) * p = 1 := by
    obtain ⟨k, rfl⟩ := hp
    push_cast
    exact (by decide : ∀ x : ZMod 8, (2*x+1)*(2*x+1) = 1) k
  obtain ⟨i, hi⟩ := miss (p*a) (p*b) (p*l)
  obtain ⟨u,v,w,e⟩ := h i.val
  by_contra! hc
  have bound : (p : ℤ) * i.val + l < c := by
    exact_mod_cast (show p*i.val+l < c from by
      have := Nat.mul_le_mul_left p (show i.val ≤ 5 by omega)
      rw [mul_comm p 5] at this
      omega)
  have hw : w = 0 := by
    by_contra hn
    have hw1 : 1 ≤ w^2 := by nlinarith [sq_pos_of_ne_zero hn]
    have := mul_le_mul_of_nonneg_left hw1 (Int.natCast_nonneg c)
    have h1 : 0 ≤ (a : ℤ)*u^2 := by positivity
    have h2 : 0 ≤ (b : ℤ)*v^2 := by positivity
    linarith
  simp only [hw, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at e
  have eq := congrArg (fun z : ℤ => (z : ZMod 8)) e
  push_cast at eq
  apply hi
  have em : (p : ZMod 8)*l + i.val =
      p*a*(u : ZMod 8)^2 + p*b*(v : ZMod 8)^2 := by
    calc
      _ = (p : ZMod 8)*l + (p*p)*i.val := by rw [pp, one_mul]
      _ = (p : ZMod 8)*(p*i.val+l) := by ring
      _ = _ := by rw [← eq]; ring
  rw [em]
  exact mem (p*a) (p*b) u v
