import OMAStatements.S_mo_362570
import Mathlib

-- Problem: mo-362570
-- Upstream: https://mathoverflow.net/questions/362570
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory ProbabilityTheory Filter OMA.S_mo_362570
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_362570.main := by
  intro Ω m P _ F W complete _ hW hall
  classical
  let A := fun x : ℝ => W 1 ⁻¹' {x}
  have null (x : ℝ) : P (A x) = 0 := by
    have law := hW.1.toIsPreBrownianReal.hasLaw_eval 1
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    unfold A
    rw [← Measure.map_apply_of_aemeasurable law.aemeasurable (measurableSet_singleton x),
      law.map_eq, measure_singleton]
  let X := fun (x : ℝ) (_ : ℝ≥0) =>
    (A x).piecewise (fun _ => x + 1) (fun _ => x)
  have sol : Solves P F W (fun _ => 0) (fun _ => 0) X := by
    intro x
    refine ⟨?_, Eventually.of_forall (fun _ => continuous_const), fun _ _ => 0,
      fun _ => measurable_const, Eventually.of_forall (fun _ => continuous_const), ?_, ?_⟩
    · intro t
      have hm : MeasurableSet[F t] (A x) :=
        F.mono (show (0 : ℝ≥0) ≤ t from bot_le) _ (complete _ (null x))
      exact measurable_const.piecewise hm measurable_const
    · intro t
      have hz (n : ℕ) : itoSum W (fun _ _ => 0) t n = fun _ => 0 := by
        funext ω
        simp [itoSum]
      simp only [hz]
      exact tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
        (Eventually.of_forall (fun _ => tendsto_const_nhds))
    · have ha : ∀ᵐ ω ∂P, ω ∉ A x := by simpa [ae_iff] using null x
      filter_upwards [ha] with ω hω
      intro t
      simp [X, hω]
  obtain ⟨N, hn, hd⟩ := hall _ _ X (differentiable_const _) (differentiable_const _)
    ⟨0, by intro x y; simp⟩ ⟨0, by intro x y; simp⟩ sol
  have ha : ∀ᵐ ω ∂P, ω ∉ N := by simpa [ae_iff] using hn
  obtain ⟨ω, hω⟩ := ha.exists
  have he : (fun x => X x 0 ω) = id := by
    apply Continuous.ext_on (dense_compl_singleton (W 1 ω)) (hd ω hω 0).continuous continuous_id
    intro x hx
    have h : W 1 ω ≠ x := Ne.symm hx
    simp [X, A, h]
  have := congrFun he (W 1 ω)
  simp [X, A] at this
