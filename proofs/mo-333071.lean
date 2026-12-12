import OMAStatements.S_mo_333071
import Mathlib

-- Problem: mo-333071
-- Upstream: https://mathoverflow.net/questions/333071
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_333071

open OMA.S_mo_333071

lemma zero_coords (a b : ℝ) (m n : ℤ) (h : diracEig a b m n = 0) :
    (m : ℝ) + a = 0 ∧ (n : ℝ) + b = 0 := by
  have hp : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  unfold diracEig at h
  have hz := (mul_eq_zero.mp h).resolve_left hp
  constructor
  · simpa using congrArg Complex.re hz
  · simpa using congrArg Complex.im hz

lemma shift_zero (a : ℝ) (m : ℤ) (ha : a = 0 ∨ a = 1 / 2)
    (h : (m : ℝ) + a = 0) : a = 0 := by
  rcases ha with ha | ha
  · exact ha
  · have he : 2 * m = (-1 : ℤ) := by
      exact_mod_cast (show 2 * (m : ℝ) = -1 by linarith)
    omega

end OMA.Aux_mo_333071

open OMA.S_mo_333071 OMA.Aux_mo_333071

theorem OMA.solution : type_of% @OMA.S_mo_333071.main := by
  intro a b ha hb
  constructor
  · constructor
    · rintro ⟨m, n, h⟩
      obtain ⟨hm, hn⟩ := zero_coords a b m n h
      exact ⟨shift_zero a m ha hm, shift_zero b n hb hn⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨0, 0, by simp [diracEig]⟩
  · intro m n
    constructor
    · intro h
      simpa using zero_coords 0 0 m n h
    · rintro ⟨rfl, rfl⟩
      simp [diracEig]
