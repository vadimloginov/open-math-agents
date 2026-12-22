import OMAStatements.S_mo_232921
import Mathlib

-- ID: mo-232921
-- UTC: 2026-12-22T04:50:36Z
-- SHA: 23f9a3f24927e5652d82aee1faba983d3880aedd
-- Model: GPT-6

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_232921.main := by
  intro Ω inst μ U K a ε m x hx
  refine le_trans (measure_mono ?_) (le_trans (measure_union_le _ _)
    (add_le_add (measure_union_le _ _) le_rfl))
  intro ω h
  change U (K ω) ω < x * Real.sqrt (K ω) at h
  by_cases hk : K ω ∈ Ioo ((1 - ε) * a) ((1 + ε) * a)
  · by_cases hu : U a ω < x * Real.sqrt ((1 + ε) * a) + m * Real.sqrt (ε * a)
    · exact Or.inl (Or.inr hu)
    · right
      refine ⟨K ω, hk, ?_⟩
      have hb := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hk.2.le) hx
      exact lt_of_lt_of_le (by linarith) (neg_le_abs (U (K ω) ω - U a ω))
  · exact Or.inl (Or.inl hk)
