import OMAStatements.S_mo_303540
import Mathlib

-- Problem: mo-303540
-- Upstream: https://mathoverflow.net/questions/303540
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_303540
open MeasureTheory Representation OMA.S_mo_303540

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [MeasurableSpace H] [BorelSpace H]
  {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

theorem prob : IsProbabilityMeasure (compactHaar H) := by
  unfold compactHaar
  constructor
  exact Measure.haarMeasure_self

theorem averaging (R : Representation ℂ H V) (hc : ContinuousAction R) :
    ∃ P : Module.End ℂ V, LinearMap.IsProj R.invariants P ∧
      (∀ x, P x = ∫ g, R g x ∂compactHaar H) ∧
      (∫ g, R.character g ∂compactHaar H) = (Module.finrank ℂ R.invariants : ℂ) := by
  let μ := compactHaar H
  let : IsProbabilityMeasure μ := prob
  let : μ.IsMulLeftInvariant := by unfold μ compactHaar; infer_instance
  let F : H → V →L[ℂ] V := fun g => (R g).toContinuousLinearMap
  have cf : Continuous F := hc
  have intF : Integrable F μ := cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let P := (∫ g, F g ∂μ).toLinearMap
  have ev (x : V) : P x = ∫ g, R g x ∂μ := ContinuousLinearMap.integral_apply intF x
  have proj : LinearMap.IsProj R.invariants P := by
    constructor
    · intro x g
      rw [ev]
      have ix : Integrable (fun h => R h x) μ :=
        (continuous_clm_apply.mp cf x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      change F g _ = _
      rw [← (F g).integral_comp_comm ix, ← integral_mul_left_eq_self (fun h => R h x) g (μ := μ)]
      simp only [map_mul]
      rfl
    · intro x hx
      rw [ev]
      simp only [show ∀ g, R g x = x from hx, integral_const, probReal_univ, one_smul]
  refine ⟨P, proj, ev, ?_⟩
  rw [← proj.trace]
  let T := ((LinearMap.trace ℂ V).comp
    (LinearMap.toContinuousLinearMap.symm : (V →L[ℂ] V) ≃ₗ[ℂ] Module.End ℂ V).toLinearMap).toContinuousLinearMap
  exact T.integral_comp_comm intF

theorem homAvg (R : Representation ℂ H V) (S : Representation ℂ H W)
    (hr : ContinuousAction R) (hs : ContinuousAction S) :
    (∫ g, S.character g * R.character g⁻¹ ∂compactHaar H) =
      (Module.finrank ℂ (IntertwiningMap R S) : ℂ) ∧
    ∀ f : V →ₗ[ℂ] W, ∃ p : V →ₗ[ℂ] W, R.IsIntertwiningMap S p ∧
      ∀ x, p x = ∫ g, S g (f (R g⁻¹ x)) ∂compactHaar H := by
  let e : (V →ₗ[ℂ] W) ≃ₗ[ℂ] (V →L[ℂ] W) := LinearMap.toContinuousLinearMap
  let := NormedAddCommGroup.induced _ _ e e.injective
  let := NormedSpace.induced ℂ _ _ e
  let A := linHom R S
  have ca : ContinuousAction A := by
    apply continuous_clm_apply.mpr
    intro f
    have c : Continuous (fun g => e (A g f)) := by
      apply continuous_clm_apply.mpr
      intro x
      unfold ContinuousAction at hr hs
      exact hs.clm_apply ((e f).continuous.comp ((continuous_clm_apply.mp hr x).comp continuous_inv))
    exact e.symm.toLinearMap.continuous_of_finiteDimensional.comp c
  obtain ⟨P, proj, ev, tr⟩ := averaging A ca
  constructor
  · rw [← (invariantsEquivIntertwiningMap R S).finrank_eq, ← tr]
    simp only [A, char_linHom, mul_comm]
  intro f
  refine ⟨P f, (mem_linHom_invariants_iff_isIntertwining _).mp (proj.map_mem f), ?_⟩
  intro x
  rw [ev]
  have ci : Continuous (fun g => A g f) := continuous_clm_apply.mp ca f
  let L : (V →ₗ[ℂ] W) →L[ℂ] W := (ContinuousLinearMap.apply ℂ W x).comp e.toLinearMap.toContinuousLinearMap
  let : IsProbabilityMeasure (compactHaar H) := prob
  exact (L.integral_comp_comm (μ := compactHaar H)
    (ci.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm

omit [MeasurableSpace H] [BorelSpace H] in
theorem semi (R : Representation ℂ H V) (hr : ContinuousAction R) :
    IsSemisimpleRepresentation R := by
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  let : IsProbabilityMeasure (compactHaar H) := prob
  constructor
  intro U
  let M := U.toSubmodule
  obtain ⟨N, hN⟩ := M.exists_isCompl
  let f := M.projection N hN
  obtain ⟨p, hp, ev⟩ := (homAvg R R hr hr).2 f
  have proj : LinearMap.IsProj M p := by
    constructor
    · intro x
      rw [ev]
      have c : Continuous (fun g => R g (f (R g⁻¹ x))) := by
        unfold ContinuousAction at hr
        exact hr.clm_apply (f.continuous_of_finiteDimensional.comp
          ((continuous_clm_apply.mp hr x).comp continuous_inv))
      apply (M.restrictScalars ℝ).convex.integral_mem M.closed_of_finiteDimensional
      · exact Filter.Eventually.of_forall fun g =>
          U.apply_mem_toSubmodule g (Submodule.projection_apply_mem hN _)
      · exact c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · intro x hx
      rw [ev]
      have eq (g : H) : R g (f (R g⁻¹ x)) = x := by
        unfold f
        rw [Submodule.projection_apply_of_mem_left hN (U.apply_mem_toSubmodule g⁻¹ hx),
          R.self_inv_apply]
      simp only [eq, integral_const, probReal_univ, one_smul]
  let K : Subrepresentation R := ⟨LinearMap.ker p, by
    intro g x hx
    change p x = 0 at hx
    change p (R g x) = 0
    rw [hp.isIntertwining, hx, map_zero]⟩
  refine ⟨K, ⟨disjoint_iff.mpr ?_, ?_⟩⟩
  · exact Subrepresentation.toSubmodule_injective proj.isCompl.inf_eq_bot
  · exact codisjoint_iff.mpr (Subrepresentation.toSubmodule_injective proj.isCompl.sup_eq_top)

end OMA.Aux_mo_303540

theorem OMA.solution : type_of% @OMA.S_mo_303540.main := by
  intro G H _ _ _ _ _ _ i n ρ hρ
  refine ⟨OMA.Aux_mo_303540.semi _ hρ, ?_⟩
  intro m σ hσ _
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  exact (OMA.Aux_mo_303540.homAvg σ (ρ.comp i) hσ hρ).1
