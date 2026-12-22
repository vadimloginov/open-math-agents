import OMAStatements.S_mo_415124
import Mathlib
-- ID: mo-415124
-- UTC: 2026-12-22T22:06:14Z
-- SHA: 7f3053ecc98c8cf7b0776e688c7777e7dc31d22a
-- Upstream main: 61d16b1e15c13dbd2d866c20273184ed56493d7b
-- Model: GPT-6
-- Still needed: a squarefree witness satisfying one branch below and
-- eventual nonvanishing modulo p of the twisted values at admissible primes.
open OMA.S_mo_415124

theorem OMA.partial_1 (m p : ℕ) [Fact p.Prime] (hp : 3 < p) :
    twisted m p = ∑ a ∈ Finset.Icc 1 (4 * m * p),
      (chi m a : ℚ_[p]) * omega p a ^ (p - 3) *
        ((a : ℚ_[p]) / (4 * m * p) - 1 / 2) := by
  apply Finset.sum_congr rfl
  intro a _
  suffices (omega p a)⁻¹ ^ 2 = omega p a ^ (p - 3) by rw [this]
  by_cases ha : (a : ZMod p) = 0
  · simp [omega, ha, WittVector.teichmuller_zero, zero_pow (show p - 3 ≠ 0 by omega)]
  rw [inv_pow]
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_add, show 2 + (p - 3) = p - 1 by omega]
  unfold omega
  rw [← PadicInt.coe_pow, ← map_pow, ← map_pow, ZMod.pow_card_sub_one_eq_one ha]
  simp

theorem OMA.partial_2 (m : ℕ) (hm : 0 < m) :
    (familyPrimes m).Infinite ↔
      (∃ n, (displayed m n).num = 0) ∨
      ∀ N : ℕ, ∃ n p : ℕ, N < n ∧ n + 2 ≤ p ∧ admissible m p ∧
        (p : ℤ) ∣ (displayed m n).num := by
  rw [Set.infinite_iff_exists_gt]
  constructor
  · intro h
    by_cases hz : ∃ n, (displayed m n).num = 0
    · exact Or.inl hz
    right
    intro N
    obtain ⟨p, ⟨ha, n, hn, hd⟩, hbig⟩ :=
      h ((Finset.range (N+1)).sup fun i => (displayed m i).num.natAbs)
    have h2 := ha.2.1
    refine ⟨n, p, ?_, by omega, ha, hd⟩
    by_contra! hsmall
    have hu : (displayed m n).num.natAbs ≤
        (Finset.range (N+1)).sup (fun i => (displayed m i).num.natAbs) :=
      Finset.le_sup (f := fun i => (displayed m i).num.natAbs) (Finset.mem_range.mpr (by omega))
    have hd' := Int.natAbs_dvd_natAbs.mpr hd
    rw [Int.natAbs_natCast] at hd'
    exact (not_le_of_gt hbig) ((Nat.le_of_dvd (Int.natAbs_pos.mpr
      (fun he => hz ⟨n, he⟩)) hd').trans hu)
  · rintro (⟨n, hn⟩ | h) N
    · obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (N + m + n + 3)
      have hc : p.Coprime m := hprime.coprime_iff_not_dvd.mpr
        (fun hd => by have := Nat.le_of_dvd hm hd; omega)
      exact ⟨p, ⟨⟨hprime, by omega, hc.symm⟩, n, by omega, by rw [hn]; exact dvd_zero _⟩, by omega⟩
    · obtain ⟨n, p, hn, hp, ha, hd⟩ := h N
      exact ⟨p, ⟨ha, n, by omega, hd⟩, by omega⟩
