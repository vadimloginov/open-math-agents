import OMAStatements.S_mo_496657
import Mathlib

-- Problem: mo-496657
-- Upstream: https://mathoverflow.net/questions/496657
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_496657.main := by
  intro M _ h k
  obtain ⟨m, hm⟩ := h
  have hs : Subsingleton (M (m - (m - k))) := by
    constructor
    intro x y
    apply DirectSum.of_injective (β := fun n : ℤ => M (m - n)) (m - k)
    exact hm.elim _ _
  rwa [sub_sub_cancel] at hs
