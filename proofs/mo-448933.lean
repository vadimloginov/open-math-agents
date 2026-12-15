import OMAStatements.S_mo_448933
import Mathlib

-- Problem: mo-448933
-- Upstream: https://mathoverflow.net/questions/448933
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory OMA.S_mo_448933
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_448933.main := by
  intro Z A D _ _ μ _ T hT m t u w L hL h0 htop ν
  have hm : ν.map T = posterior (μ.map T) L := by
    ext s hs
    unfold ν posterior
    rw [Measure.map_apply hT hs, Measure.smul_apply, Measure.smul_apply,
      withDensity_apply _ (hT hs), withDensity_apply _ hs, lintegral_map hL hT,
      setLIntegral_map hs hL hT]
    rfl
  refine ⟨?_, hm, ?_, ?_⟩
  · unfold ν posterior
    rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel h0 htop
  · intro Y _ F hF
    rw [← Measure.map_map hF hT, hm]
  · intro v hv
    have he : w ∘ observe v t ∘ T = L ∘ T := by
      funext z
      exact congrArg w (funext (hv z))
    rw [he]
