import OMAStatements.S_mo_144257
import Mathlib

-- ID: mo-144257
-- UTC: 2026-12-22T16:33:21Z
-- SHA: d86f420339c87c737b28d3a321362a608a539a8a
-- Model: GPT-6

open MeasureTheory OMA.S_mo_144257

theorem OMA.solution : type_of% @OMA.S_mo_144257.main := by
  intro μ ν p hp
  have hp0 : 0 ≤ p := by linarith
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal ((2 * |x|) ^ p)) := by
    fun_prop
  have hm₁ : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal ((2 * |z.1|) ^ p)) :=
    hm.comp measurable_fst
  refine iSup_le fun f => iSup_le fun hf => ?_
  rw [← hf.2.2.1, ← hf.2.2.2.1, lintegral_map hm measurable_fst,
    lintegral_map hm measurable_snd, ← lintegral_add_left hm₁]
  apply lintegral_mono
  intro z
  have h := abs_sub z.1 z.2
  rcases le_total |z.1| |z.2| with hxy | hyx
  · exact le_add_left (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (abs_nonneg _) (by linarith) hp0))
  · exact le_add_right (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (abs_nonneg _) (by linarith) hp0))
