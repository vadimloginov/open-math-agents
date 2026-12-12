import OMAStatements.S_mo_53362
import Mathlib

-- Problem: mo-53362
-- Upstream: https://mathoverflow.net/questions/53362
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_53362.main := by
  intro K L₁ L₂ _ _ _ _ _ _ _
  refine ⟨⟨IsAlgClosure.equiv K L₁ L₂⟩, ?_⟩
  intro φ ψ
  refine ⟨φ.symm.trans ψ, ?_⟩
  intro σ
  ext x
  change ψ (σ (ψ.symm x)) = ψ (φ.symm (φ (σ (φ.symm (φ (ψ.symm x))))))
  simp
