import OMAStatements.S_mo_94901
import Mathlib

-- Problem: mo-94901
-- Upstream: https://mathoverflow.net/questions/94901
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_94901

theorem OMA.solution : type_of% @OMA.S_mo_94901.main := by
  intro K inst k n m x a t ha f
  have recover (i : Fin n) : f (some (.inl i)) / f none = x i := by
    change a.val * x i / a.val = x i
    exact mul_div_cancel_left₀ _ ha
  refine ⟨ha, recover, le_antisymm (Subfield.closure_le.mpr ?_) (Subfield.closure_le.mpr ?_)⟩
  · intro y hy
    rcases hy with hk | ⟨i | j, rfl⟩
    · exact Subfield.subset_closure (Or.inl hk)
    · change f (some (.inl i)) / f none ∈ chartField k x
      rw [recover]
      exact Subfield.subset_closure (Or.inr ⟨i, rfl⟩)
    · exact (chartField k x).div_mem (t j).property a.property
  · intro y hy
    apply Subfield.subset_closure
    rcases hy with hk | ⟨i, rfl⟩
    · exact Or.inl hk
    · exact Or.inr ⟨.inl i, recover i⟩
