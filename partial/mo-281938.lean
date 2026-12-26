import OMAStatements.S_mo_281938
import Mathlib

-- ID: mo-281938
-- UTC: 2026-12-26T19:45:41Z
-- SHA: 939fd34373b13e5c9f97b72a11d1ae4fe9a43daf
-- Model: GPT-6
-- Divisibility holds for every ordered pair. For consecutive terms it remains
-- to exclude composite quotients, in particular simultaneous prime transitions.

open OMA.S_mo_281938 ArithmeticFunction

theorem OMA.partial_1 {a b : ℕ} (ha : IsSHC a) (hb : IsSHC b) (hab : a < b) :
    a ∣ b := by
  obtain ⟨ha, s, _, hs⟩ := ha
  obtain ⟨hb, t, _, ht⟩ := hb
  let F (u : ℝ) (n : ℕ) := (n.divisors.card : ℝ) / (n : ℝ) ^ u
  have pos (u : ℝ) (n : ℕ) (hn : 1 ≤ n) : 0 < F u n := by
    have hc := Finset.card_pos.mpr (Nat.nonempty_divisors.mpr (by omega : n ≠ 0))
    unfold F
    positivity
  have shift (u v : ℝ) (n : ℕ) (hn : 1 ≤ n) :
      F v n = F u n * (n : ℝ) ^ (u - v) := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    unfold F
    rw [Real.rpow_sub hn']
    have h := Real.rpow_pos_of_pos hn' u
    field_simp
  have mono (u v : ℝ) (h : v ≤ u) (x y : ℕ) (hx : 1 ≤ x) (hxy : x < y)
      (hf : F u x ≤ F u y) : F v x ≤ F v y := by
    rw [shift u v x hx, shift u v y (by omega)]
    exact mul_le_mul hf (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hxy.le)
      (sub_nonneg.mpr h)) (by positivity) (pos u y (by omega)).le
  have hts : t ≤ s := by
    by_contra! h
    exact (not_le_of_gt (show F s b < F s a from (hs b hb).2 hab))
      (mono t s h.le a b ha hab ((ht a ha).1 hab))
  by_contra hd
  have hg : 1 ≤ a.gcd b := Nat.gcd_pos_of_pos_left b ha
  have hl : 1 ≤ a.lcm b := Nat.lcm_pos ha hb
  have hga : a.gcd b < a := lt_of_le_of_ne (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b))
    (fun e => hd (e ▸ Nat.gcd_dvd_right a b))
  have hbl : b < a.lcm b := lt_of_le_of_ne (Nat.le_of_dvd hl (Nat.dvd_lcm_right a b))
    (fun e => hd (e.symm ▸ Nat.dvd_lcm_left a b))
  have h₁ := mono s t hts _ _ hg hga ((hs _ hg).1 hga)
  have h₂ : F t (a.lcm b) < F t b := (ht _ hl).2 hbl
  have bad := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h₂ h₁ (pos t _ hl).le (pos t a ha)
  have eq : F t (a.lcm b) * F t (a.gcd b) = F t b * F t a := by
    have H := (isMultiplicative_sigma (k := 0)).lcm_apply_mul_gcd_apply (x := a) (y := b)
    simp only [sigma_zero_apply] at H
    unfold F
    rw [mul_comm (_ / _ : ℝ) (↑a.divisors.card / (a : ℝ) ^ t), div_mul_div_comm,
      div_mul_div_comm, ← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    rw [← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul, H,
      Nat.mul_comm (a.lcm b), Nat.gcd_mul_lcm]
  exact bad.ne eq
