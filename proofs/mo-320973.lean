import OMAStatements.S_mo_320973
import Mathlib

-- Problem: mo-320973
-- Upstream: https://mathoverflow.net/questions/320973
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_320973.main := by
  refine ⟨Tropical.add_self, fun _ _ h => Tropical.add_eq_zero_iff.mp h, ?_⟩
  intro S R _ _ idem emb x y
  obtain ⟨f, hf⟩ := emb
  have hz (z : S) : f z = 0 := by
    apply add_left_cancel (a := f z)
    rw [← map_add, idem, add_zero]
  exact hf ((hz x).trans (hz y).symm)
