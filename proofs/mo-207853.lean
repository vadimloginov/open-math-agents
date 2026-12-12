import OMAStatements.S_mo_207853
import Mathlib

-- Problem: mo-207853
-- Upstream: https://mathoverflow.net/questions/207853
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_207853.main := by
  intro H _ _ d δ h lap
  have hd (x y : H) : inner ℂ (δ x) y = inner ℂ x (d y) := by
    rw [← inner_conj_symm, ← h, inner_conj_symm]
  have form (x y : H) :
      inner ℂ (lap x) y = inner ℂ (δ x) (δ y) + inner ℂ (d x) (d y) := by
    change inner ℂ (d (δ x) + δ (d x)) y = _
    rw [inner_add_left, h, hd (d x) y]
  have energy (x : H) :
      (inner ℂ (lap x) x).re = ‖δ x‖ ^ 2 + ‖d x‖ ^ 2 := by
    rw [form, Complex.add_re, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
    norm_cast
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    rw [form, hd x (δ y), h x (d y), ← inner_add_right]
    rfl
  · intro x
    rw [energy]
    exact ⟨rfl, add_nonneg (sq_nonneg _) (sq_nonneg _)⟩
  · intro x
    constructor
    · intro hx
      have e := energy x
      rw [hx, inner_zero_left, Complex.zero_re] at e
      constructor
      · apply norm_eq_zero.mp
        nlinarith [sq_nonneg ‖δ x‖]
      · apply norm_eq_zero.mp
        nlinarith [sq_nonneg ‖d x‖]
    · rintro ⟨hx, hy⟩
      simp [lap, hx, hy]
