import OMAStatements.S_mo_232921
import Mathlib

-- Problem: mo-232921
-- Upstream: https://mathoverflow.net/questions/232921
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_232921.main := by
  intro Ω _ μ U K a ε m x hx
  refine le_trans (MeasureTheory.measure_mono ?_) (le_trans (MeasureTheory.measure_union_le _ _)
    (add_le_add (MeasureTheory.measure_union_le _ _) le_rfl))
  intro ω hω
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_cases hK : K ω ∈ Set.Ioo ((1 - ε) * a) ((1 + ε) * a)
  · by_cases hd : |U (K ω) ω - U a ω| > m * Real.sqrt (ε * a)
    · exact Or.inr ⟨K ω, hK, hd⟩
    · left; right
      have h1 : Real.sqrt (K ω) ≤ Real.sqrt ((1 + ε) * a) := Real.sqrt_le_sqrt hK.2.le
      have h2 := mul_le_mul_of_nonneg_left h1 hx
      have h3 := (abs_le.mp (not_lt.mp hd)).1
      linarith
  · exact Or.inl (Or.inl hK)
