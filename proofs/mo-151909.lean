import OMAStatements.S_mo_151909
import Mathlib

-- Problem: mo-151909
-- Upstream: https://mathoverflow.net/questions/151909
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_151909.main := by
  intro E _ _ _ H _ Ψ
  let k := (InnerProductSpace.toDual ℂ H).symm Ψ
  have hk : ∀ f : H, Ψ f = @inner ℂ _ _ k f :=
    fun _ => InnerProductSpace.toDual_symm_apply.symm
  refine ⟨k, ⟨hk, ?_⟩, ?_⟩
  · intro f
    rw [hk]
    exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left k f
  · intro y hy
    apply (InnerProductSpace.toDual ℂ H).injective
    ext f
    exact (hy.1 f).symm.trans (hk f)
