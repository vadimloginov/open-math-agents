import OMAStatements.S_mo_200140
import Mathlib

-- Problem: mo-200140
-- Upstream: https://mathoverflow.net/questions/200140
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_200140.main := by
  constructor
  · intro A K _ _ hA _ _ _ B hB hint
    apply hB
    apply eq_bot_iff.mpr
    intro x hx
    have hi : IsIntegral A x := (hint.isIntegral (⟨x, hx⟩ : B)).map B.val
    obtain ⟨a, rfl⟩ := (isIntegrallyClosed_iff K).mp hA hi
    exact (⊥ : Subalgebra A K).algebraMap_mem a
  · intro A B _ _ _ P hP hmap hflat
    apply ((Module.FaithfullyFlat.iff_flat_and_proper_ideal A B).mp hflat).2 P hP
    rw [Ideal.smul_top_eq_map, hmap]
    rfl
