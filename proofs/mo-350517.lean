import OMAStatements.S_mo_350517
import Mathlib

-- Problem: mo-350517
-- Upstream: https://mathoverflow.net/questions/350517
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_350517.main := by
  intro ΩX Ω0 instX inst0 dX del delBar Fp iStar rStar hsq hi hr hs
    k ω η₁ σ hω hF hσ
  let β := iStar (k + 1) η₁ - del k σ
  have hb : del (k + 1) β + delBar (k + 1) β = 0 := by
    unfold β
    rw [map_sub, map_sub, hsq, sub_zero, ← add_sub_assoc, hi, hω, hσ, sub_self]
  let η := η₁ - rStar (k + 1) β
  have hd : dX (k + 1) η = ω := by
    unfold η
    rw [map_sub, hω, hr, hb, map_zero, sub_zero]
  have he : iStar (k + 1) η = del k σ := by
    unfold η
    rw [map_sub, hs]
    exact sub_sub_cancel _ _
  have hf : iStar (k + 1) η ∈ Fp (k + 1) := he.symm ▸ hF
  refine ⟨η, hd, hf, he, ?_⟩
  intro η'
  rw [map_sub, hd, sub_eq_zero, map_sub (iStar (k + 1))]
  exact and_congr_right fun _ => ⟨fun h => (Fp _).sub_mem h hf, fun h => by
    simpa using (Fp _).add_mem h hf⟩
