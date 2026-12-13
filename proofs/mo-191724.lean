import OMAStatements.S_mo_191724
import Mathlib

-- Problem: mo-191724
-- Upstream: https://mathoverflow.net/questions/191724
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_191724.main := by
  intro H _ _ _ A h
  unfold OMA.S_mo_191724.representedClosure
  let : CStarAlgebra A.topologicalClosure :=
    StarSubalgebra.cstarAlgebra _ (h_closed := A.isClosed_topologicalClosure)
  let : CommCStarAlgebra A.topologicalClosure :=
    { (inferInstance : CStarAlgebra A.topologicalClosure) with
      mul_comm := (A.commRingTopologicalClosure h).mul_comm }
  let e := gelfandStarTransform A.topologicalClosure
  have he : Isometry e := gelfandTransform_isometry _
  have hd : DenseRange (Set.inclusion A.le_topologicalClosure) := by
    exact (denseRange_inclusion_iff A.le_topologicalClosure).2 (Set.Subset.refl _)
  exact ⟨_, _, inferInstance, inferInstance, e, he,
    e.surjective.denseRange.comp hd he.continuous⟩
