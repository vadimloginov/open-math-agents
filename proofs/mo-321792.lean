import OMAStatements.S_mo_321792
import Mathlib

-- Problem: mo-321792
-- Upstream: https://mathoverflow.net/questions/321792
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_321792.main := by
  intro R _ _
  let Φ := IsFractionRing.ringEquivOfRingEquivHom R (FractionRing R)
  refine ⟨Φ, IsFractionRing.ringEquivOfRingEquivHom_injective R (FractionRing R), ?_⟩
  intro σ
  have h : ∀ r : R, Φ σ (algebraMap R (FractionRing R) r) =
      algebraMap R (FractionRing R) (σ r) := by
    intro r
    simp [Φ]
  refine ⟨h, ?_⟩
  intro τ hτ
  have e : τ.toRingHom = (Φ σ).toRingHom :=
    IsFractionRing.ringHom_ext (fun r : R => (hτ r).trans (h r).symm)
  exact RingEquiv.ext (fun x => RingHom.congr_fun e x)
