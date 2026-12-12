import OMAStatements.S_mo_319341
import Mathlib

-- Problem: mo-319341
-- Upstream: https://mathoverflow.net/questions/319341
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


open OMA.S_mo_319341

theorem OMA.solution : type_of% @OMA.S_mo_319341.main := by
  intro lam h
  have hp (k : ℕ) : 0 < 1 + lam k := by have := h k; positivity
  have coeff (s : ℝ) (u : ℕ → ℝ) (k : ℕ) :
      sobolevInner lam s u (spectralBasis lam s k) =
        (1 + lam k) ^ (s / 2) * u k := by
    unfold sobolevInner
    rw [tsum_eq_single k]
    · simp only [spectralBasis, if_true]
      rw [mul_comm (u k), ← mul_assoc, ← Real.rpow_add (hp k), show s + -s / 2 = s / 2 by ring]
    · intro i hi
      simp [spectralBasis, hi]
  refine ⟨?_, ?_, ?_⟩
  · intro s j k
    rw [coeff]
    by_cases hj : j = k
    · subst j
      simp only [spectralBasis, if_true]
      rw [← Real.rpow_add (hp k), show s / 2 + -s / 2 = 0 by ring, Real.rpow_zero]
    · simp [spectralBasis, hj, Ne.symm hj]
  · intro s u
    refine ⟨coeff s u, tsum_congr fun k => ?_, ?_⟩
    · rw [coeff, pow_two, mul_mul_mul_comm, ← Real.rpow_add (hp k),
        show s / 2 + s / 2 = s by ring]
    · intro hz
      funext k
      have hk := hz k
      rw [coeff] at hk
      exact (mul_eq_zero.mp hk).resolve_left (Real.rpow_pos_of_pos (hp k) _).ne'
  · intro a b k j
    by_cases hj : j = k
    · subst j
      simp only [spectralBasis, if_true]
      rw [← Real.rpow_add (hp k), show (a - b) / 2 + -a / 2 = -b / 2 by ring]
    · simp [spectralBasis, hj]
