import OMAStatements.S_mo_430184
import Mathlib

-- Problem: mo-430184
-- Upstream: https://mathoverflow.net/questions/430184
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_430184.main := by
  intro M N _ _
  rintro ⟨h⟩
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit ℝ
  have shrink (X : Type) [TopologicalSpace X] :
      ContinuousMap.HomotopyEquiv (X × ℝ) X :=
    ((ContinuousMap.HomotopyEquiv.refl X).prodCongr e).trans
      (Homeomorph.prodUnique X Unit).toHomotopyEquiv
  exact ⟨(shrink M).symm.trans (h.toHomotopyEquiv.trans (shrink N))⟩
