import OMAStatements.S_mo_222561
import Mathlib

-- Problem: mo-222561
-- Upstream: https://mathoverflow.net/questions/222561
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Sol222561
open OMA.S_mo_222561

theorem natpow (p k : Nat) : Int.ofNat (p ^ k) = (Int.ofNat p) ^ k := by
  simp only [Int.ofNat_eq_natCast, Int.natCast_pow]

theorem powadd (q : Int) (a b : Nat) : q ^ (a + b) = q ^ a * q ^ b := by
  induction b with
  | zero => simp
  | succ b ih => rw [← Nat.add_assoc, Int.pow_succ, Int.pow_succ, ih]; grind

theorem pospow (q : Int) (h : 0 < q) (k : Nat) : q ^ k ≠ 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Int.pow_succ]; exact Int.mul_ne_zero ih (by omega)

theorem exact (p : Nat) (h5 : 5 ≤ p) (k : Nat) (u m : Int)
    (hm : m = (Int.ofNat p) ^ k * u) (hu : ¬ (Int.ofNat p) ∣ u) : HasExactVal p k m := by
  unfold HasExactVal
  rw [natpow, natpow, hm]
  refine ⟨⟨u, rfl⟩, ?_⟩
  rintro ⟨c, hc⟩
  apply hu
  refine ⟨c, ?_⟩
  have hq : (0 : Int) < Int.ofNat p := by simp; omega
  apply Int.eq_of_mul_eq_mul_left (pospow _ hq k)
  rw [hc, Int.pow_succ]; grind

theorem pm (p : Nat) (hp : IsPrimeNat p) (u v : Int) (hu : ¬ (Int.ofNat p) ∣ u)
    (hv : ¬ (Int.ofNat p) ∣ v) : ¬ (Int.ofNat p) ∣ u * v := by
  intro h
  rcases hp.2 u v h with h | h
  · exact hu h
  · exact hv h

theorem small (p : Nat) (h5 : 5 ≤ p) (c : Int) (h0 : 0 < c) (h4 : c < 5) :
    ¬ (Int.ofNat p) ∣ c := by
  intro h
  have := Int.le_of_dvd h0 h
  simp at this; omega

theorem two (p : Nat) (hp : IsPrimeNat p) (h5 : 5 ≤ p) (k : Nat) :
    ¬ (Int.ofNat p) ∣ 2 ^ k := by
  induction k with
  | zero => exact small p h5 _ (by decide) (by decide)
  | succ k ih => rw [Int.pow_succ]; exact pm p hp _ _ ih (small p h5 _ (by decide) (by decide))

theorem unit1 (p : Nat) (h5 : 5 ≤ p) (t : Int) : ¬ (Int.ofNat p) ∣ 1 + Int.ofNat p * t := by
  intro h
  apply small p h5 1 (by decide) (by decide)
  obtain ⟨c, hc⟩ := h
  exact ⟨c - t, by rw [Int.mul_sub, ← hc]; grind⟩

end OMA.Sol222561

theorem OMA.solution : type_of% @OMA.S_mo_222561.main := by
  open OMA.S_mo_222561 OMA.Sol222561 in
  refine ⟨?_, ?_⟩
  · unfold Part2ExplicitTwoIsogeny c4E2 c4E1 discE2 discE1
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b x y h
      grind
    · intro a b; grind
    · intro a b; grind
    · intro a b; grind
  · intro p hp h5
    have U := unit1 p h5
    have T := two p hp h5
    have P := pm p hp
    have S := small p h5
    have E := exact p h5
    have N : ∀ k, Int.ofNat (p ^ k) = (Int.ofNat p) ^ k := fun k => natpow p k
    generalize hq : Int.ofNat p = q at U T P S E N
    refine ⟨?_, ?_, ?_⟩
    · intro n hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [N]
      have e1 : q ^ (m + 1) = q * q ^ m := by rw [powadd]; simp only [Int.pow_succ, Int.pow_zero]; grind
      have e2 : q ^ (2 * (m + 1)) = (q * q ^ m) * (q * q ^ m) := by
        rw [Nat.two_mul, powadd, e1]
      have e0 : q ^ 0 = 1 := by simp
      generalize q ^ m = B at e1 e2
      unfold c4E2 c4E1 discE2 discE1
      refine ⟨E 0 (2 ^ 4 * (1 + q * (-3 * B))) _ ?_ (P _ _ (T 4) (U _)),
        E 0 (2 ^ 4 * (1 + q * (12 * B))) _ ?_ (P _ _ (T 4) (U _)),
        E _ (2 ^ 4 * (1 + q * (-4 * B))) _ ?_ (P _ _ (T 4) (U _)),
        E _ (2 ^ 8 * ((1 + q * (-4 * B)) * (1 + q * (-4 * B)))) _ ?_
          (P _ _ (T 8) (P _ _ (U _) (U _)))⟩
      all_goals grind
    · intro n hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [N]
      have e1 : q ^ (m + 1 + 2) = q * q * q * q ^ m := by rw [powadd, powadd]; simp only [Int.pow_succ, Int.pow_zero]; grind
      have e2 : q ^ (6 + 2 * (m + 1)) = q * q * q * q * q * q * (q * q ^ m) * (q * q ^ m) := by
        rw [powadd, Nat.two_mul, powadd, powadd]; simp only [Int.pow_succ, Int.pow_zero]; grind
      have e3 : q ^ (6 + (m + 1)) = q * q * q * q * q * q * (q * q ^ m) := by
        rw [powadd, powadd]; simp only [Int.pow_succ, Int.pow_zero]; grind
      have e4 : q ^ 2 = q * q := by simp [Int.pow_succ]
      generalize q ^ m = B at e1 e2 e3
      unfold c4E2 c4E1 discE2 discE1
      refine ⟨E 2 (2 ^ 4 * (1 + q * (-3 * B))) _ ?_ (P _ _ (T 4) (U _)),
        E 2 (2 ^ 4 * (1 + q * (12 * B))) _ ?_ (P _ _ (T 4) (U _)),
        E _ (2 ^ 4 * (1 + q * (-4 * B))) _ ?_ (P _ _ (T 4) (U _)),
        E _ (2 ^ 8 * ((1 + q * (-4 * B)) * (1 + q * (-4 * B)))) _ ?_
          (P _ _ (T 8) (P _ _ (U _) (U _)))⟩
      all_goals grind
    · simp only [N]
      have e6 : q ^ 6 = q * q * q * q * q * q := by simp [Int.pow_succ]
      have e4 : q ^ 2 = q * q := by simp [Int.pow_succ]
      unfold c4E2 c4E1 discE2 discE1
      refine ⟨E 2 (-(2 ^ 4 * 3)) _ ?_ ?_, E 2 (2 ^ 6 * 3) _ ?_ (P _ _ (T 6) (S 3 (by decide) (by decide))),
        E 6 (-(2 ^ 6)) _ ?_ ?_, E 6 (2 ^ 12) _ ?_ (T 12)⟩
      · grind
      · rw [Int.dvd_neg]; exact P _ _ (T 4) (S 3 (by decide) (by decide))
      · grind
      · grind
      · rw [Int.dvd_neg]; exact T 6
      · grind
