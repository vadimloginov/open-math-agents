import OMAStatements.S_mo_380999
import Mathlib

-- Problem: mo-380999
-- Upstream: https://mathoverflow.net/questions/380999
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_380999.main := by
  intro X _ _ _ A h
  have hg (q : ℚ) : IsGδ (A q) := by
    simpa using h {q} isCompact_singleton
  obtain ⟨f, hf⟩ := exists_surjective_nat ℚ
  exact ⟨⟨A ∘ f, fun n => hg (f n), (hf.iUnion_comp A).symm⟩,
    MeasurableSet.iUnion fun q => (hg q).measurableSet⟩
