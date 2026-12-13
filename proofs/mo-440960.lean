import OMAStatements.S_mo_440960
import Mathlib

-- Problem: mo-440960
-- Upstream: https://mathoverflow.net/questions/440960
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open MeasureTheory


theorem OMA.solution : type_of% @OMA.S_mo_440960.main := by
  intro X m m₀ μ _ hm A B hA hB
  unfold OMA.S_mo_440960.condCouplingRect
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Set.indicator_univ, condExp_const hm, setIntegral_const]
    simp [Measure.real]
  · rw [setIntegral_univ, integral_condExp hm, integral_indicator hB, setIntegral_const]
    simp [Measure.real]
  · intro ha
    rw [setIntegral_condExp hm ((integrable_const _).indicator hB) ha,
      setIntegral_indicator hB, setIntegral_const]
    simp [Measure.real]
  · let f := fun S : Set X => S.indicator (fun _ => (1 : ℝ))
    have rect (S T : Set X) (hs : MeasurableSet S) :
        (∫ x in S, μ[f T | m] x ∂μ) = ∫ x, μ[f S | m] x * μ[f T | m] x ∂μ := by
      have e : f S * μ[f T | m] = S.indicator μ[f T | m] := by
        ext x
        by_cases hx : x ∈ S <;> simp [f, hx]
      have hi : Integrable (f S * μ[f T | m]) μ := by
        rw [e]
        exact integrable_condExp.indicator hs
      have he := condExp_mul_of_stronglyMeasurable_right
        (stronglyMeasurable_condExp) hi ((integrable_const _).indicator hs)
      rw [← integral_indicator hs, ← e, ← integral_condExp hm]
      exact integral_congr_ae he
    exact (rect A B hA).trans ((integral_congr_ae (Filter.Eventually.of_forall
      fun x => mul_comm _ _)).trans (rect B A hB).symm)
