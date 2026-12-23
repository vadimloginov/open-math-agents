import OMAStatements.S_must_large_multiplicative_subgroups_of_prime_fields_contain_p_0085
import Mathlib

-- ID: must-large-multiplicative-subgroups-of-prime-fields-contain-p-0085
-- UTC: 2026-12-23T21:06:56Z
-- SHA: 1f08482d0841709752254084fb80c3ceacb3fc10
-- Model: GPT-6
-- The size bound alone does not supply divisibility by six.
-- Subgroups of other orders remain to be treated.

theorem OMA.partial_1 (p : ℕ) [Fact p.Prime] (H : Subgroup (ZMod p)ˣ)
    (h : 6 ∣ Nat.card H) :
    ∃ x ∈ H, ∃ y ∈ H, ∃ z ∈ H, (x : ZMod p) + (y : ZMod p) = (z : ZMod p) := by
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic H)
  obtain ⟨k, hk⟩ := h
  have pos : 0 < Nat.card H := Nat.card_pos
  let u := g ^ k
  let a : ZMod p := ((u : (ZMod p)ˣ) : ZMod p)
  have ne (j : ℕ) (hj : 0 < j) (hj' : j < 6) : a^j ≠ 1 := by
    intro he
    have hu : u^j = 1 := by
      apply Subtype.ext
      apply Units.ext
      simpa [a] using he
    rw [show u = g^k from rfl, ← pow_mul] at hu
    have hd := orderOf_dvd_of_pow_eq_one hu
    rw [hg, hk] at hd
    have := Nat.le_of_dvd (show 0 < k*j by nlinarith) hd
    nlinarith
  have h6 : a^6 = 1 := by
    have hu : u^6 = 1 := by
      change (g^k)^6 = 1
      rw [← pow_mul, mul_comm, ← hk, ← hg, pow_orderOf_eq_one]
    simpa [a] using congrArg (fun v : H => ((v : (ZMod p)ˣ) : ZMod p)) hu
  have h3 : a^3 + 1 = 0 := by
    apply (mul_eq_zero.mp (show (a^3 - 1)*(a^3 + 1) = 0 by linear_combination h6)).resolve_left
    exact sub_ne_zero.mpr (ne 3 (by decide) (by decide))
  have ha : a + 1 ≠ 0 := by
    intro e
    apply ne 2 (by decide) (by decide)
    linear_combination (a-1)*e
  have eq := (mul_eq_zero.mp (show (a+1)*(1+a^2-a) = 0 by linear_combination h3)).resolve_left ha
  refine ⟨1, H.one_mem, (u : (ZMod p)ˣ)^2, H.pow_mem u.property 2, u, u.property, ?_⟩
  rw [Units.val_one, Units.val_pow_eq_pow_val]
  exact sub_eq_zero.mp eq
