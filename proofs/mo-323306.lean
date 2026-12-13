import OMAStatements.S_mo_323306
import Mathlib

-- Problem: mo-323306
-- Upstream: https://mathoverflow.net/questions/323306
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_323306

theorem OMA.solution : type_of% @OMA.S_mo_323306.main := by
  intro X inst w
  refine ⟨?_, ?_, ?_⟩
  · intro y
    refine ⟨sub_self _, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    simp only [Real.dist_eq, horofunction, NNReal.coe_one, one_mul, sub_sub_sub_cancel_right]
    exact abs_dist_sub_le a b y
  · intro y z
    let f := fun x : X => |horofunction w y x - horofunction w z x|
    have upper (x : X) : f x ≤ 2 * dist y z := by
      unfold f horofunction
      have hx := abs_le.mp (abs_dist_sub_le y z x)
      have hw := abs_le.mp (abs_dist_sub_le y z w)
      rw [dist_comm y x, dist_comm z x] at hx
      rw [dist_comm y w, dist_comm z w] at hw
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have bound : 2 * dist y z ∈ upperBounds (Set.range f) := by
      rintro _ ⟨x, rfl⟩
      exact upper x
    refine ⟨?_, csSup_le (show (Set.range f).Nonempty from ⟨_, Set.mem_range_self w⟩) bound⟩
    have eval (x : X) : f x ≤ sSup (Set.range f) :=
      le_csSup ⟨_, bound⟩ (Set.mem_range_self x)
    have hy := (abs_le.mp (eval y)).1
    have hz := (abs_le.mp (eval z)).2
    change dist y z ≤ sSup (Set.range f)
    simp only [horofunction, dist_self, dist_comm z y] at hy hz
    linarith
  · intro y z h
    have hy := congrFun h y
    have hz := congrFun h z
    simp only [horofunction, dist_self, dist_comm z y] at hy hz
    exact dist_eq_zero.mp (by linarith)
