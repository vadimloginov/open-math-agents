import OMAStatements.S_mo_405171
import Mathlib

-- Problem: mo-405171
-- Upstream: https://mathoverflow.net/questions/405171
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_405171.main := by
  intro F _ _
  constructor
  · intro d hd
    rw [← Nat.card_eq_fintype_card, ← Nat.card_units, Nat.coprime_comm]
    constructor
    · intro hs
      obtain ⟨g, hg⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α := Fˣ)).mp inferInstance
      obtain ⟨x, hx⟩ := hs g
      have hne : x ≠ 0 := by
        intro he
        exact g.ne_zero (hx.symm.trans (by simp [he, zero_pow (by omega : d ≠ 0)]))
      let u := Units.mk0 x hne
      have hu : u ^ d = g := Units.ext (by simpa [u] using hx)
      have heq : orderOf u = Nat.card Fˣ :=
        Nat.dvd_antisymm (orderOf_dvd_natCard u) (by rw [← hg, ← hu]; exact orderOf_pow_dvd d)
      rw [← hu, orderOf_pow, heq] at hg
      have hp : 0 < Nat.card Fˣ := Nat.card_pos
      have hpos := Nat.gcd_pos_of_pos_left d hp
      change Nat.gcd (Nat.card Fˣ) d = 1
      by_contra hn
      exact (Nat.div_lt_self hp (show 1 < Nat.gcd (Nat.card Fˣ) d by omega)).ne hg
    · intro hc x
      by_cases hx : x = 0
      · exact ⟨0, (zero_pow (by omega : d ≠ 0)).trans hx.symm⟩
      obtain ⟨u, hu⟩ := hc.pow_left_bijective.surjective (Units.mk0 x hx)
      exact ⟨u, by simpa using congrArg Units.val hu⟩
  · intro p _ _
    exact PerfectRing.bijective_frobenius
