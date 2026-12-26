import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic

-- ID: mo-450771
-- UTC: 2026-12-26T09:14:00.128Z
-- SHA: 9a845704e3f38145661c09b724460d10d418177e
-- Model: GPT-6
-- A prime above n can rule out a solution via a nonsquare.
-- Missing: existence of a suitable prime for every n other than 2.
theorem OMA.partial_1 (n k p d : ℕ) [Fact p.Prime] (hp : n + d + 1 = p)
    (h : n.factorial + 1 = k * (k + 1) / 2) :
    let f : ZMod p := (-1) ^ (d + 1) * d.factorial
    IsSquare (f * (9 * f + 8)) := by
  have aux : (n.factorial : ZMod p) * ((-1) ^ (d + 1) * d.factorial) = 1 := by
    clear h
    induction d generalizing n with
    | zero =>
      have he : n = p - 1 := by omega
      rw [he, ZMod.wilsons_lemma]
      simp
    | succ d ih =>
      have ht := ih (n+1) (by omega)
      rw [Nat.factorial_succ, Nat.cast_mul] at ht
      have he : ((n+1 : ℕ) : ZMod p) = - ((d+1 : ℕ) : ZMod p) := by
        apply eq_neg_of_add_eq_zero_left
        rw [← Nat.cast_add, show n+1+(d+1)=p by omega, ZMod.natCast_self]
      rw [he] at ht
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ (-1 : ZMod p) (d+1)]
      linear_combination ht
  have he : k * (k+1) = 2 * (n.factorial + 1) := by
    have hm : 2 ∣ k * (k+1) := by
      rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact dvd_mul_of_dvd_left ⟨m, by omega⟩ _
      · exact dvd_mul_of_dvd_right ⟨m+1, by omega⟩ _
    rw [h, Nat.mul_div_cancel' hm]
  have hc := congrArg (Nat.cast : ℕ → ZMod p) he
  push_cast at hc
  intro f
  change (n.factorial : ZMod p) * f = 1 at aux
  refine ⟨f * (2 * k + 1), ?_⟩
  linear_combination -4 * f^2 * hc - 8 * f * aux

#print axioms OMA.partial_1
