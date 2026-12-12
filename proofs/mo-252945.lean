import OMAStatements.S_mo_252945
import Mathlib

-- Problem: mo-252945
-- Upstream: https://mathoverflow.net/questions/252945
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_252945.main := by
  intro H _ _ _ _ P _ h μ
  have hi : Integrable (fun x : H => x) P := h.integrable (by norm_num)
  have hs : Integrable (fun x : H => ‖x‖ ^ 2) P := by
    have h' : MemLp (id : H → H) (↑(2 : ℕ)) P := by simpa using h
    exact h'.integrable_norm_pow (by decide)
  have expand (p : H) :
      ∫ x, ‖p - x‖ ^ 2 ∂P = ‖p‖ ^ 2 - 2 * inner ℝ p μ + ∫ x, ‖x‖ ^ 2 ∂P := by
    have hc : Integrable (fun x : H => 2 * inner ℝ p x) P :=
      (hi.const_inner (𝕜 := ℝ) p).const_mul 2
    simp_rw [norm_sub_sq_real]
    have hd : Integrable (fun x => ‖p‖ ^ 2 - 2 * inner ℝ p x) P :=
      (integrable_const _).sub hc
    rw [integral_add hd hs,
      integral_sub (integrable_const _) hc, integral_const_mul, integral_inner hi]
    simp [μ]
  have bias (p : H) :
      ∫ x, ‖p - x‖ ^ 2 ∂P = (∫ x, ‖x - μ‖ ^ 2 ∂P) + ‖p - μ‖ ^ 2 := by
    simp_rw [norm_sub_rev _ μ]
    rw [expand, expand, norm_sub_sq_real, real_inner_self_eq_norm_sq,
      real_inner_comm μ p]
    ring
  refine ⟨bias, fun p => ⟨fun hp => ?_, ?_⟩⟩
  · have hm := hp μ
    rw [bias, bias μ, sub_self, norm_zero] at hm
    by_contra hn
    have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
    nlinarith
  · rintro rfl q
    rw [bias, bias q, sub_self, norm_zero]
    nlinarith [sq_nonneg ‖q - μ‖]
