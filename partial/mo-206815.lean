import OMAStatements.S_mo_206815
import Mathlib

-- ID: mo-206815
-- UTC: 2026-12-26T19:14:58Z
-- Source: b45dc4169362a5fc707e8cb62144114b8e19f413
-- Model: GPT-6
-- Reject a permutation before exponentiation if its total exponent exceeds
-- the logarithmic budget. A polynomial-time search and TM2 proof remain open.

open OMA.S_mo_206815

theorem OMA.partial_1 (s : Input) :
    Accepts s ↔ ∃ π : Equiv.Perm (Fin s.n),
      let q := fun i => s.primes (π i)
      (s.triples.map (fun (_,j,k) => q j * q k)).sum ≤ Nat.log 2 s.bound.natAbs ∧
      ((s.triples.map (fun (i,j,k) => q i ^ (q j * q k))).prod : ℕ) < s.bound := by
  constructor
  · rintro ⟨π, h⟩
    refine ⟨π, ?_, h⟩
    let q := fun i => s.primes (π i)
    let e := fun t : Fin s.n × Fin s.n × Fin s.n => q t.2.1 * q t.2.2
    let f := fun t : Fin s.n × Fin s.n × Fin s.n => q t.1 ^ e t
    have lower (l : List (Fin s.n × Fin s.n × Fin s.n)) :
        2 ^ (l.map e).sum ≤ (l.map f).prod := by
      induction l with
      | nil => simp
      | cons t l ih =>
        simp only [List.map_cons, List.sum_cons, List.prod_cons, pow_add]
        exact Nat.mul_le_mul (Nat.pow_le_pow_left (s.prime (π t.1)).two_le _) ih
    change ((s.triples.map f).prod : ℤ) < s.bound at h
    have hu : (s.triples.map f).prod < s.bound.natAbs := by omega
    change (s.triples.map e).sum ≤ Nat.log 2 s.bound.natAbs
    by_contra! hbad
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) s.bound.natAbs).not_ge
      ((Nat.pow_le_pow_right (by decide : 0 < 2) hbad).trans
        ((lower s.triples).trans hu.le))
  · rintro ⟨π, _, h⟩
    exact ⟨π, h⟩
