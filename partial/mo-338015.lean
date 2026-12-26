import OMAStatements.S_mo_338015
import Mathlib
-- ID: mo-338015
-- UTC: 2026-12-26T17:45:45Z
-- Source: d276b151ea3645ff9d1307ab21ae2de8233a9144
-- Model: GPT-6
-- This restricts the orders contributing to the numerator. The multiplicities
-- of the surviving orders still need an asymptotic upper bound.
open OMA.S_mo_338015

theorem OMA.partial_1 (k d : ℕ)
    (h : 0 < classes k (fun m => ∃ e, HasExponent m e d)) :
    d ∣ k ∧ ∀ p : ℕ, p.Prime → p ∣ k → p ∣ d := by
  classical
  unfold classes at h
  obtain ⟨q⟩ := (Nat.card_pos_iff.mp h).1
  induction q using Quot.inductionOn with
  | _ law =>
    obtain ⟨m, ⟨e, ha, hu, hi⟩, b, hd, hall, hmin⟩ := law
    suffices aux : ∀ (G : Type) [Fintype G] (m : G → G → G) (e b : G),
        (∀ x y z, m (m x y) z = m x (m y z)) →
        (∀ x, m e x = x ∧ m x e = x) →
        (∀ x, ∃ y, m x y = e ∧ m y x = e) →
        (∀ a, (fun x => m x a)^[d] b = b) →
        (∀ i, 0 < i → i < d → ∃ a, (fun x => m x a)^[i] b ≠ b) →
        d ∣ Fintype.card G ∧ ∀ p : ℕ, p.Prime → p ∣ Fintype.card G → p ∣ d by
      simpa only [Fintype.card_fin] using aux (Fin k) m e b ha hu hi hall hmin
    intro G inst m e b ha hu hi hall hmin
    let group : Group G := {
      mul := m
      mul_assoc := ha
      one := e
      one_mul := fun a => (hu a).1
      mul_one := fun a => (hu a).2
      inv := fun a => (hi a).choose
      inv_mul_cancel := fun a => (hi a).choose_spec.2 }
    have it (a : G) (n : ℕ) : (fun x => m x a)^[n] b = b * a ^ n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih, pow_succ, ← mul_assoc]
        rfl
    have hp (a : G) : a ^ d = 1 := by
      apply mul_left_cancel (a := b)
      rw [← it, hall, mul_one]
    have he : Monoid.exponent G = d := by
      refine le_antisymm (Nat.le_of_dvd hd (Monoid.exponent_dvd_of_forall_pow_eq_one hp)) ?_
      by_contra! hlt
      obtain ⟨a, hn⟩ := hmin _ (Monoid.exponent_pos_of_exists d hd hp) hlt
      exact hn (by rw [it, Monoid.pow_exponent_eq_one, mul_one])
    constructor
    · rw [← he]
      exact Group.exponent_dvd_card
    · intro p hprime hpk
      let fact : Fact p.Prime := ⟨hprime⟩
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card (G := G) p hpk
      rw [← hx]
      exact orderOf_dvd_of_pow_eq_one (hp x)
