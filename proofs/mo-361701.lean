import OMAStatements.S_mo_361701
import Mathlib

-- Problem: mo-361701
-- Upstream: https://mathoverflow.net/questions/361701
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_361701

open CategoryTheory MorphismProperty OMA.S_mo_361701

universe u

theorem factor :
    ∃ F : FunctorialFactorizationData (leftAnodyne.{u}) (leftFibrations.{u}),
      ∀ f : Arrow SSet.{u},
        transfiniteCompositionsOfShape (coproducts.{u} leftHorns.{u}).pushouts ℕ
          (F.i.app f) := by
  let := Cardinal.fact_isRegular_aleph0.{u}
  let := Cardinal.orderBotAleph0OrdToType.{u}
  have : MorphismProperty.IsSmall.{u} leftHorns.{u} := by
    unfold leftHorns
    have (n : ℕ) : MorphismProperty.IsSmall.{u}
        (MorphismProperty.ofHoms
          (fun i : Fin (n + 1) ↦ (SSet.horn.{u} (n + 1) i.castSucc).ι)) :=
      isSmall_ofHoms ..
    exact isSmall_iSup _
  have : IsCardinalForSmallObjectArgument leftHorns.{u} Cardinal.aleph0.{u} :=
    { preservesColimit := by
        intro A B X Y i hi f hf
        have : IsFinitelyPresentable.{u} A := by
          simp only [leftHorns, iSup_iff] at hi
          obtain ⟨n, ⟨j⟩⟩ := hi
          infer_instance
        infer_instance }
  refine ⟨SmallObject.functorialFactorizationData leftHorns.{u} Cardinal.aleph0.{u}, ?_⟩
  intro f
  let e : ℕ ≃o Cardinal.aleph0.{u}.ord.ToType :=
    ULift.orderIso.{u}.symm.trans
      (OrderIso.ofRelIsoLT (Nonempty.some (by simp [← Ordinal.type_eq])))
  rw [transfiniteCompositionsOfShape_eq_of_orderIso _ e]
  exact SmallObject.transfiniteCompositionsOfShape_ιObj leftHorns.{u} Cardinal.aleph0.{u} f.hom

end OMA.Aux_mo_361701

theorem OMA.solution : type_of% @OMA.S_mo_361701.main := by
  exact OMA.Aux_mo_361701.factor
