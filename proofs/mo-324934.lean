import OMAStatements.S_mo_324934
import Mathlib

-- Problem: mo-324934
-- Upstream: https://mathoverflow.net/questions/324934
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_324934.main := by
  intro X
  refine ⟨?_, ?_, ?_⟩
  · intro hX P _ _ f _ hf A hA
    refine ⟨A, ?_, Set.inter_eq_self_of_subset_left hA⟩
    have hc := (hX.preimage hf).mono hA
    have hs : IsSigmaCompact A := by
      simpa using isSigmaCompact_biUnion (S := fun x => {x}) hc
        (fun _ _ => isCompact_singleton.isSigmaCompact)
    obtain ⟨K, hK, he⟩ := hs
    exact ⟨K, hK, he.symm⟩
  · intro h P hp
    exact h P Subtype.val continuous_subtype_val Subtype.val_injective
  · intro h A hA
    obtain ⟨C, ⟨K, hK, he⟩, hc⟩ := h Set.univ isClosed_univ.polishSpace
      (Subtype.val ⁻¹' A) (Set.preimage_mono hA)
    refine ⟨Subtype.val '' C, ?_, ?_⟩
    · refine ⟨fun n => Subtype.val '' K n, fun n => (hK n).image continuous_subtype_val, ?_⟩
      rw [he, Set.image_iUnion]
    · ext x
      have hx := Set.ext_iff.mp hc ⟨x, Set.mem_univ x⟩
      simpa using hx
