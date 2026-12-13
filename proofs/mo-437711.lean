import OMAStatements.S_mo_437711
import Mathlib

-- Problem: mo-437711
-- Upstream: https://mathoverflow.net/questions/437711
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_437711.main := by
  intro n X E _ _ _
  have hc (σ : Equiv.Perm (Fin n)) :
      Continuous (OMA.S_mo_437711.permAction (X := X) σ) :=
    continuous_pi fun i => continuous_apply (σ⁻¹ i)
  refine ⟨fun x => rfl, ?_, hc, ?_, ?_⟩
  · intro σ τ x
    funext i
    unfold OMA.S_mo_437711.permAction
    rw [mul_inv_rev]
    rfl
  · intro free σ p hp
    exact free σ p.2 (congrArg Prod.snd hp)
  · intro h σ
    exact ((hc σ).comp continuous_fst).prodMk ((h σ).comp continuous_snd)
