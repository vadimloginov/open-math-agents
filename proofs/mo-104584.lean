import OMAStatements.S_mo_104584
import Mathlib

-- Problem: mo-104584
-- Upstream: https://mathoverflow.net/questions/104584
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_104584.main := by
  intro k F ι _ _ _ A fg ff cover
  have fields : ∀ i, IsField (A i) := by
    intro i
    refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, ?_⟩
    intro a ha
    have h : (a : F) ≠ 0 := fun e => ha (Subtype.ext e)
    have ht : Ideal.span {a} = ⊤ := by
      apply ((Module.FaithfullyFlat.iff_flat_and_ideal_smul_eq_top (A i) F).mp (ff i)).2
      apply top_unique
      intro x _
      have hx := Submodule.smul_mem_smul
        (Ideal.subset_span (Set.mem_singleton a))
        (Submodule.mem_top : x / (a : F) ∈ (⊤ : Submodule (A i) F))
      rwa [show a • (x / (a : F)) = x from mul_div_cancel₀ x h] at hx
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (show (1 : A i) ∈ Ideal.span {a} by rw [ht]; trivial)
    exact ⟨b, hb.symm⟩
  refine ⟨fields, ⟨fun x => ?_⟩⟩
  obtain ⟨i, hx⟩ := cover x
  let := (fields i).toField
  have := (A i).fg_iff_finiteType.mp (fg i)
  have := finite_of_finite_type_of_isJacobsonRing k (A i)
  exact ((Algebra.IsIntegral.isIntegral (R := k) (⟨x, hx⟩ : A i)).map
    (A i).val).isAlgebraic
