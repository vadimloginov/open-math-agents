import OMAReductions.R_oeis_a090315_R1
import Mathlib

-- Step oeis-a090315.R1.H1: hypothesis H1 of reduction oeis-a090315.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a090315


namespace OMA.AuxStep

lemma nines (n : ℕ) :
    Nat.digits 10 (10 ^ n - 1) = List.replicate n 9 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 0 < 10 ^ n := by positivity
    rw [pow_succ', show 10 * 10 ^ n - 1 = 9 + 10 * (10 ^ n - 1) by omega,
      Nat.digits_add 10 (by decide) 9 _ (by decide) (Or.inl (by decide)),
      ih, List.replicate_succ]

lemma large (b : ℕ) :
    ∃ n : ℕ, 0 < 10 ^ n - 1 ∧ b < (Nat.divisors (10 ^ n - 1)).card := by
  induction b with
  | zero =>
    exact ⟨1, by decide, Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, by decide⟩⟩⟩
  | succ b ih =>
    obtain ⟨n, hn, hb⟩ := ih
    have he : 10 ^ (n + n) - 1 = (10 ^ n - 1) * (10 ^ n + 1) := by
      rw [pow_add]
      generalize 10 ^ n = x at *
      obtain ⟨y, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show x ≠ 0 by omega)
      simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
      ring_nf
      omega
    refine ⟨n + n, ?_⟩
    rw [he]
    have hl := lt_mul_of_one_lt_right hn (show 1 < 10 ^ n + 1 by omega)
    have hp := hn.trans hl
    refine ⟨hp, lt_of_le_of_lt hb (Finset.card_lt_card ⟨Nat.divisors_subset_of_dvd
      hp.ne' (dvd_mul_right _ _), ?_⟩)⟩
    intro hs
    exact hl.not_ge (Nat.le_of_dvd hn (Nat.mem_divisors.mp
      (hs (Nat.mem_divisors.mpr ⟨dvd_refl _, hp.ne'⟩))).1)

end OMA.AuxStep

theorem OMA.solution : OMA.R_oeis_a090315_R1.H1 := by
  unfold OMA.R_oeis_a090315_R1.H1
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨n, hn, hb⟩ := OMA.AuxStep.large b
  refine ⟨_, ⟨Nat.zero_lt_of_lt hb, 10 ^ n - 1, hn, rfl, ?_⟩, hb⟩
  unfold OMA.S_oeis_a090315.revNum
  rw [OMA.AuxStep.nines, List.reverse_replicate, ← OMA.AuxStep.nines, Nat.ofDigits_digits]
