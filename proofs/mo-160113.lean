import OMAStatements.S_mo_160113
import Mathlib

-- Problem: mo-160113
-- Upstream: https://mathoverflow.net/questions/160113
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory OMA.S_mo_160113

theorem OMA.solution : type_of% @OMA.S_mo_160113.main := by
  intro n m b μ fin
  let f := fun (v : EuclideanSpace ℝ (Fin (n + 1))) (ξ : Sphere n) =>
    |@inner ℝ _ _ ξ.1 v|
  have hc : ∀ v, Continuous (f v) := fun v =>
    (continuous_subtype_val.inner (𝕜 := ℝ) (continuous_const (y := v))).abs
  have hi : ∀ v, Integrable (f v) μ := fun v =>
    (hc v).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨fun v => integral_nonneg (fun _ => abs_nonneg _), ?_, ?_, ?_⟩
  · intro c v
    unfold cosineTransform
    simp only [inner_smul_right, abs_mul, integral_const_mul]
  · intro v w
    change (∫ ξ, f (v + w) ξ ∂μ) ≤ (∫ ξ, f v ξ ∂μ) + ∫ ξ, f w ξ ∂μ
    rw [← integral_add (hi v) (hi w)]
    apply integral_mono (hi _) ((hi v).add (hi w))
    intro ξ
    simp only [f, Pi.add_apply, inner_add_right]
    exact abs_add_le _ _
  · have hz (v) : cosineTransform μ v = 0 ↔
        ∀ ξ ∈ μ.support, @inner ℝ _ _ ξ.1 v = 0 := by
      change (∫ ξ, f v ξ ∂μ) = 0 ↔ _
      rw [integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) (hi v)]
      constructor
      · intro h ξ hξ
        have hs : μ.support ⊆ {x | f v x = 0} :=
          Measure.support_subset_of_isClosed (isClosed_eq (hc v) continuous_const) h
        exact abs_eq_zero.mp (hs hξ)
      · intro h
        filter_upwards [Measure.support_mem_ae (μ := μ)] with ξ hξ
        exact abs_eq_zero.mpr (h ξ hξ)
    constructor
    · intro h v hv
      by_contra! hn
      exact hv (h v ((hz v).mpr hn))
    · intro h v hv
      by_contra hn
      obtain ⟨ξ, hξ, hne⟩ := h v hn
      exact hne ((hz v).mp hv ξ hξ)
