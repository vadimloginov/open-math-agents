import OMAStatements.S_mo_512638
import Mathlib

-- Problem: mo-512638
-- Upstream: https://mathoverflow.net/questions/512638
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_512638.main := by
  intro A P hn _ hd
  choose f hf using fun s : P => hn s.val s.property
  refine ⟨f, ?_, hf⟩
  intro s t h
  apply Subtype.ext
  by_contra hne
  have d : Disjoint s.val t.val := hd s.property t.property hne
  exact Set.disjoint_left.mp d (hf s) (h.symm ▸ hf t : f s ∈ t.val)
