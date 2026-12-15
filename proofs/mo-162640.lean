import OMAStatements.S_mo_162640
import Mathlib

-- Problem: mo-162640
-- Upstream: https://mathoverflow.net/questions/162640
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Filter MeasureTheory
open scoped ZeroAtInfty


open OMA.S_mo_162640
namespace OMA.Aux_mo_162640

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

lemma unitD (f : StrongDual ℂ (GroupL1 G)) : dualTranslate 1 f = f := by
  apply ContinuousLinearMap.ext
  intro u
  change f (Lp.compMeasurePreserving _ (measurePreserving_mul_left Measure.haar (1 : G)⁻¹) u) = _
  simp [show (fun y : G => y) = id from rfl]

lemma mulD (f : StrongDual ℂ (GroupL1 G)) (g x : G) :
    dualTranslate x (dualTranslate g f) = dualTranslate (g*x) f := by
  apply ContinuousLinearMap.ext
  intro u
  change f (Lp.compMeasurePreserving _ (measurePreserving_mul_left Measure.haar g⁻¹)
    (Lp.compMeasurePreserving _ (measurePreserving_mul_left Measure.haar x⁻¹) u)) =
    f (Lp.compMeasurePreserving _ (measurePreserving_mul_left Measure.haar (g*x)⁻¹) u)
  rw [← Lp.compMeasurePreserving_comp_apply]
  simp [Function.comp_def, mul_assoc]

variable (n : StrongDual ℂ (StrongDual ℂ (GroupL1 G)))

lemma bound (f : StrongDual ℂ (GroupL1 G)) (x : G) :
    ‖coefficient n f x‖ ≤ ‖n‖ * ‖f‖ := by
  refine (n.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg n))
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f)
  intro u
  simpa [dualTranslate, OMA.S_mo_162640.translate] using f.le_opNorm (translate x u)

lemma value {T : StrongDual ℂ (GroupL1 G) →L[ℂ] C₀(G, ℂ)} (h : Represents n T)
    (f : StrongDual ℂ (GroupL1 G)) (x : G) : T f x = coefficient n f x := by
  simpa [coefficient] using (h.2 f x 1).symm.trans (h.1 _)

end OMA.Aux_mo_162640

open OMA.Aux_mo_162640

theorem OMA.solution : type_of% @OMA.S_mo_162640.main := by
  intro G _ _ _ _ _ _ _ n
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro hn
    let L : StrongDual ℂ (GroupL1 G) →ₗ[ℂ] C₀(G, ℂ) :=
      { toFun := fun f => ⟨⟨coefficient n f, (hn f).1⟩, (hn f).2⟩
        map_add' := by
          intro f k
          apply DFunLike.ext
          intro x
          exact n.map_add (dualTranslate x f) (dualTranslate x k)
        map_smul' := by
          intro c f
          apply DFunLike.ext
          intro x
          exact n.map_smul c (dualTranslate x f) }
    have hL : ∀ f, ‖L f‖ ≤ ‖n‖ * ‖f‖ := by
      intro f
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      exact BoundedContinuousFunction.norm_le_of_nonempty.mpr (bound n f)
    refine ⟨L.mkContinuous ‖n‖ hL, ⟨?_, ?_⟩, ?_⟩
    · intro f
      exact congrArg n (unitD f)
    · intro f g x
      exact congrArg n (mulD f g x)
    · intro T h
      apply ContinuousLinearMap.ext
      intro f
      exact DFunLike.ext _ _ (value n h f)
  · rintro ⟨T, h, _⟩ f
    rw [show coefficient n f = ⇑(T f) from (funext (value n h f)).symm]
    exact ⟨(T f).continuous, (T f).zero_at_infty'⟩
  · intro T h
    apply le_antisymm
    · apply T.opNorm_le_bound (norm_nonneg n)
      intro f
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
      intro x
      change ‖T f x‖ ≤ _
      rw [value n h]
      exact bound n f x
    · apply n.opNorm_le_bound (norm_nonneg T)
      intro f
      rw [← h.1 f]
      exact ((T f).toBCF.norm_coe_le_norm 1).trans (T.le_opNorm f)
  · intro hn hne
    obtain ⟨f, hf⟩ : ∃ f, n f ≠ 0 := by
      by_contra! h
      exact hne (ContinuousLinearMap.ext h)
    obtain ⟨K, hK, hs⟩ := Filter.mem_cocompact.mp
      ((hn f).2.eventually (eventually_ne_nhds hf.symm))
    apply hK.of_isClosed_subset
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun k => isClosed_eq (hn k).1 continuous_const
    · intro g hg
      by_contra h
      exact hs h (hg f)
