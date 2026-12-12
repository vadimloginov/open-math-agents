import OMAStatements.S_mo_473987
import Mathlib

-- Problem: mo-473987
-- Upstream: https://mathoverflow.net/questions/473987
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_473987.main := by
  constructor
  · intro X _ f hf h
    refine ⟨OnePoint.isOpen_range_coe.preimage hf, ?_⟩
    rw [← OnePoint.compl_infty, Set.preimage_compl, dense_iff_closure_eq, closure_compl]
    have hi := interior_mono (subset_closure (s := f ⁻¹' ({OnePoint.infty} : Set (OnePoint ℂ))))
    rw [h] at hi
    rw [Set.eq_empty_of_subset_empty hi, Set.compl_empty]
  · intro X _
    constructor
    · intro h U V hU hV hd
      exact ExtremallyDisconnected.disjoint_closure_of_disjoint_isOpen hd hU hV
    · intro h
      refine ⟨fun U hU => ?_⟩
      have hd := h U (closure U)ᶜ hU isClosed_closure.isOpen_compl
        (disjoint_compl_right.mono_left subset_closure)
      rw [closure_compl] at hd
      exact (Set.Subset.antisymm (Set.disjoint_compl_right_iff_subset.mp hd)
        interior_subset).symm ▸ isOpen_interior
