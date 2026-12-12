import OMAStatements.S_mo_255272
import Mathlib

-- Problem: mo-255272
-- Upstream: https://mathoverflow.net/questions/255272
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_255272.main := by
  intro U _ _ _ Q hQ
  refine ⟨?_, ?_, ?_⟩
  · ext x
    rw [Submodule.mem_orthogonal, LinearMap.mem_ker]
    change _ ↔ Q x = 0
    constructor
    · intro h
      have hz : inner ℝ (Q (Q x)) x = 0 := h _ ⟨Q x, rfl⟩
      rw [hQ] at hz
      exact inner_self_eq_zero.mp hz
    · rintro hx _ ⟨y, rfl⟩
      change inner ℝ (Q y) x = 0
      rw [hQ, hx, inner_zero_right]
  · intro x _
    rw [Submodule.mem_orthogonal]
    intro y hy
    change Q y = 0 at hy
    rw [← hQ, hy, inner_zero_left]
  · intro x y h
    apply Subtype.ext
    apply sub_eq_zero.mp
    have hk : x.val - y.val ∈ LinearMap.ker Q.toLinearMap := by
      change Q (x.val - y.val) = 0
      rw [map_sub, sub_eq_zero]
      exact h
    exact inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hk
      ((LinearMap.ker Q.toLinearMap)ᗮ.sub_mem x.property y.property))
