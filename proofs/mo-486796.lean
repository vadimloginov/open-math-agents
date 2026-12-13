import OMAStatements.S_mo_486796
import Mathlib

-- Problem: mo-486796
-- Upstream: https://mathoverflow.net/questions/486796
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_486796.main := by
  intro n P A H hP hHerm h _
  rw [sub_mul, one_mul, sub_eq_zero] at h
  have ha := h.symm
  have hadj : Aᴴ * P = Aᴴ := by
    simpa only [conjTranspose_mul, hHerm] using congrArg Matrix.conjTranspose ha
  have ht : trace (P * H * P) = trace (P * H) := by
    rw [trace_mul_comm (P * H) P, ← Matrix.mul_assoc, hP]
  have hs : trace (A * Aᴴ) =
      ∑ i : Fin n, ∑ j : Fin n, ((‖A i j‖ ^ 2 : ℝ) : ℂ) := by
    simp [Matrix.trace, Matrix.mul_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  refine ⟨ha, ?_, ?_⟩
  · rw [← Matrix.mul_assoc P A, ha, Matrix.mul_assoc, hadj]
  rw [trace_sub, ht, hs]
  simp only [Complex.sub_re, Complex.re_sum, Complex.ofReal_re]
  exact ⟨trivial, trivial, sub_le_self _ (by positivity)⟩
