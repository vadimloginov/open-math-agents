import OMAStatements.S_mo_29590
import Mathlib

-- Problem: mo-29590
-- Upstream: https://mathoverflow.net/questions/29590
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_29590.main := by
  intro R _ h
  have nil : ∀ a : R, a * a = 0 → a = 0 := by
    intro a ha
    have := h a
    rw [pow_succ, pow_two, ha, zero_mul] at this
    exact this.symm
  have idem : ∀ e : R, e * e = e → ∀ y, e * y = y * e := by
    intro e he y
    have he' : ∀ z, z * e * e = z * e := by intro z; rw [mul_assoc, he]
    have h1 : (e * y - e * y * e) * (e * y - e * y * e) = 0 := by
      have : (e * y - e * y * e) * (e * y - e * y * e) =
          e * y * e * y - e * y * e * y * e - e * y * e * e * y + e * y * e * e * y * e := by
        noncomm_ring
      rw [this, he']; abel
    have h2 : (y * e - e * y * e) * (y * e - e * y * e) = 0 := by
      have : (y * e - e * y * e) * (y * e - e * y * e) =
          y * e * y * e - y * e * e * y * e - e * y * e * y * e + e * y * e * e * y * e := by
        noncomm_ring
      rw [this, he', he']; abel
    have a1 := sub_eq_zero.mp (nil _ h1)
    have a2 := sub_eq_zero.mp (nil _ h2)
    rw [a1, a2]
  have x4 : ∀ x : R, x ^ 4 = x ^ 2 := by
    intro x
    rw [show x ^ 4 = x * x ^ 3 from pow_succ' x 3, h x, pow_two]
  have sqc : ∀ x y : R, x ^ 2 * y = y * x ^ 2 := by
    intro x y
    apply idem
    rw [← pow_add, x4]
  have two : ∀ x y : R, 2 * x * y = y * (2 * x) := by
    intro x y
    have e1 : (x + 1) ^ 2 * y - y * (x + 1) ^ 2 =
        (x ^ 2 * y - y * x ^ 2) + (2 * x * y - y * (2 * x)) := by noncomm_ring
    rw [sqc (x + 1) y, sqc x y, sub_self, sub_self, zero_add] at e1
    exact (sub_eq_zero.mp e1.symm)
  have three : ∀ x y : R, 3 * x * y = y * (3 * x) := by
    intro x y
    set a := x + x ^ 2 with ha
    have ha2 : a * a = 2 * a := by
      have e : (x + x ^ 2) * (x + x ^ 2) = x ^ 2 + 2 * x ^ 3 + x ^ 4 := by noncomm_ring
      rw [ha, e, h x, x4]; noncomm_ring
    have ha3 : 3 * a = 0 := by
      have e3 := h a
      have : a ^ 3 = 4 * a := by
        rw [show a ^ 3 = a * (a * a) by noncomm_ring, ha2]
        rw [show a * (2 * a) = 2 * (a * a) by noncomm_ring, ha2]; noncomm_ring
      rw [this] at e3
      have : 3 * a = 4 * a - a := by noncomm_ring
      rw [this, e3, sub_self]
    have e3x : 3 * x = 3 * a - 3 * x ^ 2 := by rw [ha]; noncomm_ring
    rw [e3x, ha3, zero_sub]
    have := sqc x y
    calc -(3 * x ^ 2) * y = -(3 * (x ^ 2 * y)) := by noncomm_ring
      _ = -(3 * (y * x ^ 2)) := by rw [this]
      _ = y * -(3 * x ^ 2) := by noncomm_ring
  intro x y
  have e : x * y - y * x = (3 * x * y - y * (3 * x)) - (2 * x * y - y * (2 * x)) := by
    noncomm_ring
  rw [three x y, two x y, sub_self, sub_self, sub_self] at e
  exact sub_eq_zero.mp e
