import OMAStatements.S_mo_424900
import Mathlib

-- Problem: mo-424900
-- Upstream: https://mathoverflow.net/questions/424900
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_424900.main := by
  intro α β r
  simp only [OMA.S_mo_424900.perpR, OMA.S_mo_424900.perpL, Set.subset_def, Set.mem_ofPred_eq]
  refine ⟨fun A B => ⟨fun h a ha b hb => h b hb a ha, fun h b hb a ha => h a ha b hb⟩,
    fun A a ha b hb => hb a ha, fun B b hb a ha => ha b hb,
    fun A A' h b hb a ha => hb a (h a ha), fun A => ?_⟩
  ext b
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun h a ha => h a (fun b' hb' => hb' a ha), fun h a ha => ha b h⟩
