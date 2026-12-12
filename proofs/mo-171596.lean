import OMAStatements.S_mo_171596
import Mathlib

-- Problem: mo-171596
-- Upstream: https://mathoverflow.net/questions/171596
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_171596.main := by
  let I := Ideal.span ({2 * X, X ^ 4} : Set (Polynomial ℤ))
  let J := Ideal.span ({X ^ 2 + 2 * X, X ^ 4} : Set (Polynomial ℤ))
  let x := Ideal.Quotient.mk I X
  let y := Ideal.Quotient.mk J X
  have hx : 2 * x = 0 := by
    have h : 2 * X ∈ I := Ideal.subset_span (by simp)
    simpa [map_ofNat, x] using (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  have hx4 : x ^ 4 = 0 := by
    have h : X ^ 4 ∈ I := Ideal.subset_span (by simp)
    simpa [x] using (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  have hy : y ^ 2 + 2 * y = 0 := by
    have h : X ^ 2 + 2 * X ∈ J := Ideal.subset_span (by simp)
    simpa [map_ofNat, y] using (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  have hy4 : y ^ 4 = 0 := by
    have h : X ^ 4 ∈ J := Ideal.subset_span (by simp)
    simpa [y] using (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  refine ⟨?_, ?_, ?_, hy4, ?_, ?_⟩
  · intro h
    have f : I ≤ RingHom.ker (eval₂RingHom (Int.castRingHom (ZMod 4)) 2) := by
      apply Ideal.span_le.mpr
      simp [Set.insert_subset_iff, RingHom.mem_ker]
      decide
    have e := RingHom.mem_ker.mp (f (Ideal.Quotient.eq_zero_iff_mem.mp h))
    simp at e
    revert e
    decide
  · change (1 + x) ^ 4 = 1
    linear_combination (2 + 3*x + 2*x^2) * hx + hx4
  · change y ^ 2 = -2 * y
    linear_combination hy
  · change 8 * y = 0
    linear_combination (y^2 - 2*y + 4) * hy - hy4
  · intro h
    have f : J ≤ RingHom.ker (eval₂RingHom (Int.castRingHom (ZMod 16)) (-2)) := by
      apply Ideal.span_le.mpr
      simp [Set.insert_subset_iff, RingHom.mem_ker]
      decide
    have h' : Ideal.Quotient.mk J (4 * X) = 0 := by
      simpa [map_ofNat] using h
    have e := RingHom.mem_ker.mp (f (Ideal.Quotient.eq_zero_iff_mem.mp h'))
    simp at e
    revert e
    decide
