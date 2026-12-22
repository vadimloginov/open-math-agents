import OMAStatements.S_mo_248389
import Mathlib

-- ID: mo-248389
-- UTC: 2026-12-22T16:10:56Z
-- Source: ca30f01eafa91fed669be2f88a7f2afda1d97898
-- Model: GPT-6

open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_248389.main := by
  intro F G hF hG cF cG sF sG f hf h1
  have eqB (m : MeasurableSpace ℝ) (hm : m ≤ borel ℝ)
      [@MeasurableSpace.CountablyGenerated ℝ m] [@MeasurableSingletonClass ℝ m] :
      m = borel ℝ := by
    refine le_antisymm hm ?_
    intro s hs
    have h : @Measurable ℝ ℝ (borel ℝ) m id := fun _ h => hm _ h
    simpa only [Set.image_id] using
      (@MeasurableSet.image_of_measurable_injOn ℝ ℝ m s id _ (borel ℝ) _
        hs h Function.injective_id.injOn)
  refine ⟨eqB F hF, eqB G hG, ?_⟩
  have ht := ae_lt_top hf (μ := volume) (by rw [h1]; simp)
  rw [integrable_withDensity_iff hf ht]
  simpa only [Pi.neg_def, neg_mul, mul_neg, mul_comm] using
    (integrable_neg_iff (μ := volume) (f := fun x => (f x).toReal * Real.log (f x).toReal))
