import OMAStatements.S_mo_7106
import Mathlib

-- Problem: mo-7106
-- Upstream: https://mathoverflow.net/questions/7106
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_7106.main := by
  have h : IsLocalHomeomorph Complex.exp := by
    intro w
    have d := (Complex.hasStrictDerivAt_exp w).hasStrictFDerivAt_equiv (Complex.exp_ne_zero w)
    exact ⟨d.toOpenPartialHomeomorph Complex.exp, d.mem_toOpenPartialHomeomorph_source, rfl⟩
  refine ⟨h, ?_, ?_⟩
  · intro w
    obtain ⟨e, hw, he⟩ := h w
    rw [he]
    refine ⟨e.target, e.symm, e.open_target, e.map_source hw, e.left_inv hw,
      fun _ hz => e.right_inv hz, ?_⟩
    intro z hz
    have hz' : Complex.exp (e.symm z) = z := by rw [he, e.right_inv hz]
    have hn : z ≠ 0 := hz' ▸ Complex.exp_ne_zero _
    have hd := Complex.hasDerivAt_exp (e.symm z)
    rw [hz', he] at hd
    have ds := e.hasDerivAt_symm hz hn hd
    exact ⟨ds, by rw [ds.deriv, mul_inv_cancel₀ hn]⟩
  · intro w
    refine ⟨w + 2 * Real.pi * Complex.I, ?_, ?_⟩
    · simp [Complex.I_ne_zero, Real.pi_ne_zero]
    · rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
