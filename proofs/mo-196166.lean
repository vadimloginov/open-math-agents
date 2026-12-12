import OMAStatements.S_mo_196166
import Mathlib

-- Problem: mo-196166
-- Upstream: https://mathoverflow.net/questions/196166
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_196166.main := by
  intro X ι _ U hU hcover
  constructor
  · intro h i j
    exact h.preimage continuous_subtype_val
  intro h
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro p hp
  have covers (x : X) : ∃ i, x ∈ U i := by
    apply Set.mem_iUnion.mp
    rw [hcover]
    exact Set.mem_univ x
  obtain ⟨i, hi⟩ := covers p.1
  obtain ⟨j, hj⟩ := covers p.2
  have ho := ((hU i).prod (hU j)).isOpenMap_subtype_val _ (h i j).isOpen_compl
  refine ⟨_, ?_, ho, ⟨⟨p, hi, hj⟩, hp, rfl⟩⟩
  rintro _ ⟨q, hq, rfl⟩
  exact hq
