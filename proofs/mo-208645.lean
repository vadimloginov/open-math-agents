import OMAStatements.S_mo_208645
import Mathlib

-- Problem: mo-208645
-- Upstream: https://mathoverflow.net/questions/208645
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_208645

lemma vieta (s : ℤ) : ∀ n : ℕ, ∀ a b : ℤ, 0 ≤ a → 0 ≤ b → a ≤ b → a + b ≤ n →
    a ^ 2 + b ^ 2 = s * (a * b + 1) → IsCoprime a b → s = 1 := by
  intro n
  induction n with
  | zero =>
    intro a b ha hb hab hn h hc
    have ha0 : a = 0 := by push_cast at hn; omega
    have hb0 : b = 0 := by push_cast at hn; omega
    subst ha0 hb0
    exact absurd hc not_isCoprime_zero_zero
  | succ n ih =>
    intro a b ha hb hab hn h hc
    rcases eq_or_lt_of_le ha with ha0 | hapos
    · subst ha0
      obtain ⟨u, v, huv⟩ := hc
      have hvb : v * b = 1 := by linarith
      have hs : s * v ^ 2 = 1 := by
        have : b ^ 2 = s := by linarith
        rw [← this]; linear_combination (v * b + 1) * hvb
      have hs0 : 0 ≤ s := by nlinarith
      exact Int.eq_one_of_mul_eq_one_right hs0 hs
    · have hspos : 0 < s := by
        by_contra hcon
        push Not at hcon
        have : s * (a * b + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcon (by positivity)
        nlinarith [sq_pos_of_pos hapos, sq_nonneg b]
      set b' := s * a - b with hb'
      have heq' : b' ^ 2 + a ^ 2 = s * (b' * a + 1) := by
        rw [hb']; linear_combination h
      have hprod : b' * b = a ^ 2 - s := by rw [hb']; linear_combination -h
      have hb'0 : 0 ≤ b' := by
        by_contra hcon
        push Not at hcon
        have : b' * a + 1 ≤ 0 := by nlinarith
        nlinarith
      have hb'a : b' < a := by nlinarith
      have hc' : IsCoprime b' a := by
        obtain ⟨u, v, huv⟩ := hc
        exact ⟨-v, u + v * s, by rw [hb']; linear_combination huv⟩
      exact ih b' a hb'0 ha hb'a.le (by push_cast at hn ⊢; linarith) heq' hc'

lemma core (p : ℕ) (hp : p.Prime) (k l : ℕ) (hk : 1 ≤ k) (hkl : k ≤ l)
    (h : (k : ℤ) * l * p + k + l = (p : ℤ) ^ 3) : False := by
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hkl' : (k : ℤ) ≤ l := by exact_mod_cast hkl
  have hkp : (k : ℤ) < p := by
    by_contra hcon
    push Not at hcon
    have : (p : ℤ) * p ≤ k * l :=
      mul_le_mul hcon (hcon.trans hkl') (by positivity) (by positivity)
    nlinarith
  have hkp' : k < p := by exact_mod_cast hkp
  set s : ℤ := (p : ℤ) ^ 2 - k * l with hs
  have hl : (l : ℤ) = s * p - k := by rw [hs]; linear_combination h
  have hkey : (k : ℤ) ^ 2 + (p : ℤ) ^ 2 = s * (k * p + 1) := by
    linear_combination -hs + (k : ℤ) * hl
  have hcop : IsCoprime (k : ℤ) (p : ℤ) := by
    rw [Nat.isCoprime_iff_coprime]
    apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  have h1 := vieta s (k + p) k p (by positivity) (by positivity) hkp.le (by push_cast; exact le_rfl)
    hkey hcop
  rw [h1] at hkey
  nlinarith

end OMA.Aux_mo_208645

theorem OMA.solution : type_of% @OMA.S_mo_208645.main := by
  intro p hp ⟨a, k, h1, h2, hdvd, ha⟩
  subst ha
  obtain ⟨b, hb⟩ := hdvd
  have hp2 := hp.two_le
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp at h1
    · exact h
  have hb2 : 2 ≤ b := by
    rcases b with _ | _ | b
    · simp at hb
    · simp at hb; omega
    · omega
  have hmod : b % p = 1 := by
    have e1 : (p ^ 4 + 1) % p = 1 := by
      rw [Nat.add_mod, show p ^ 4 = p * p ^ 3 by ring, Nat.mul_mod_right, Nat.one_mod_eq_one.mpr
        (by omega)]
      simp [Nat.one_mod_eq_one.mpr (show p ≠ 1 by omega)]
    rw [hb, Nat.mul_mod, Nat.add_mod, Nat.mul_mod_left] at e1
    simpa [Nat.one_mod_eq_one.mpr (show p ≠ 1 by omega), Nat.mod_mod] using e1
  have hbl : b = p * (b / p) + 1 := by
    have := Nat.div_add_mod b p
    omega
  set l := b / p
  have hl : 1 ≤ l := by
    rcases Nat.eq_zero_or_pos l with h | h
    · rw [h] at hbl; omega
    · exact h
  have hZ : ((p : ℤ) ^ 4 + 1) = ((k : ℤ) * p + 1) * b := by exact_mod_cast hb
  have hbZ : (b : ℤ) = p * l + 1 := by exact_mod_cast hbl
  have hpZ : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have heq : (k : ℤ) * l * p + k + l = (p : ℤ) ^ 3 := by
    have : (p : ℤ) * ((k : ℤ) * l * p + k + l - (p : ℤ) ^ 3) = 0 := by
      rw [hbZ] at hZ; linear_combination -hZ
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hpZ
    · linarith
  rcases le_total k l with hkl | hkl
  · exact OMA.Aux_mo_208645.core p hp k l hk hkl heq
  · exact OMA.Aux_mo_208645.core p hp l k hl hkl (by linear_combination heq)
