import OMAStatements.S_oeis_a205301
import Mathlib

-- ID: oeis-a205301
-- UTC: 2026-12-22T17:08:48Z
-- SHA: aa13f81d01fb838eacc6187652b32a1b8f9a95e7
-- Model: GPT-6

open OMA.S_oeis_a205301

-- The last zero alone implies eventual binary Goldbach. Existence of
-- the last occurrences and their strict ordering remain to be proved.
theorem OMA.partial_1 {r : ℕ} (hr : IsRamanujanPrime r) : r.Prime := by
  obtain ⟨n, hn, hb, hmin⟩ := hr
  change ramanujanBound n r at hb
  cases r with
  | zero =>
    have h := hb 0 (by simp)
    simp at h
    omega
  | succ m =>
    by_contra hp
    have he : Nat.primeCounting (m+1) = Nat.primeCounting m := by
      rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_succ, if_neg hp,
        Nat.primesLE_card_eq_primeCounting]
    suffices h : ramanujanBound n m from Nat.not_succ_le_self m (hmin h)
    intro x hx
    by_cases h : ((m+1 : ℕ) : ℝ) ≤ x
    · exact hb x h
    have hf : ⌊x⌋₊ = m := Nat.floor_eq_iff ((Nat.cast_nonneg m).trans hx) |>.mpr
      ⟨hx, by push_cast at h; exact lt_of_not_ge h⟩
    have hi := hb (m+1 : ℕ) le_rfl
    rw [Nat.floor_natCast, he] at hi
    rw [hf]
    exact hi.trans (Nat.sub_le_sub_left
      (Nat.monotone_primeCounting (Nat.floor_mono (div_le_div_of_nonneg_right
        (le_of_not_ge h) (by norm_num)))) _)

theorem OMA.partial_2
    (h : ∃ a : ℕ → ℕ,
      (∀ n : ℕ, IsGreatest {k : ℕ | decompositionCount k = n} (a n)) ∧ StrictMono a) :
    ∃ b : ℕ, ∀ k > b, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * k := by
  obtain ⟨a, ha, _⟩ := h
  refine ⟨a 0, fun k hk => ?_⟩
  have hn : decompositionCount k ≠ 0 := fun he => hk.not_ge ((ha 0).2 he)
  unfold decompositionCount at hn
  obtain ⟨⟨p,q⟩, hp, hq, _, hs⟩ := Set.nonempty_of_ncard_ne_zero hn
  exact ⟨p, q, OMA.partial_1 hp, OMA.partial_1 hq, hs⟩
