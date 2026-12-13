import OMAStatements.S_mo_439588
import Mathlib

-- Problem: mo-439588
-- Upstream: https://mathoverflow.net/questions/439588
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_439588.main := by
  intro I inst
  constructor
  · intro h
    let _ : WellFoundedLT I := ⟨h⟩
    refine ⟨fun i => (Cardinal.aleph (Ordinal.typein LT.lt i)).out, ?_⟩
    intro i j hij
    simpa only [Cardinal.mk_out, Cardinal.aleph_lt_aleph] using
      (Ordinal.typein_lt_typein LT.lt).mpr hij
  · rintro ⟨X, h⟩
    exact Subrelation.wf (fun {i j} => h i j) (InvImage.wf (fun i => Cardinal.mk (X i)) wellFounded_lt)
