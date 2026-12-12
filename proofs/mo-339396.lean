import OMAStatements.S_mo_339396
import Mathlib

-- Problem: mo-339396
-- Upstream: https://mathoverflow.net/questions/339396
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_339396.main := by
  intro H _ _ T _ hpos
  have bound (x : H) : ‖x‖ ≤ ‖T x + x‖ := by
    rw [add_comm]
    have h : 0 ≤ RCLike.re (inner ℂ x (T x)) := hpos x
    nlinarith [@norm_add_sq ℂ _ _ _ _ x (T x), sq_nonneg ‖T x‖,
      norm_nonneg (x + T x)]
  refine ⟨bound, ?_⟩
  intro x y h
  change T x + x = T y + y at h
  have hz : T (x - y) + (x - y) = 0 := by
    rw [map_sub, sub_add_sub_comm, h, sub_self]
  have hb := bound (x - y)
  rw [hz, norm_zero] at hb
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hb (norm_nonneg _)))
