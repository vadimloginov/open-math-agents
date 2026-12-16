import OMAStatements.S_mo_195711
import Mathlib

-- Problem: mo-195711
-- Upstream: https://mathoverflow.net/questions/195711
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty HomotopicalAlgebra

universe w v₁ v₂ u₁ u₂

theorem OMA.rlp_strictMap_aux {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    {L : C ⥤ D} {U : D ⥤ C} (adj : L ⊣ U) (I : MorphismProperty C) :
    (I.strictMap L).rlp = I.rlp.inverseImage U := by
  ext X Y p
  constructor
  · intro h A B i hi
    exact (adj.hasLiftingProperty_iff i p).1 (h _ ⟨hi⟩)
  · rintro h _ _ _ ⟨hi⟩
    exact (adj.hasLiftingProperty_iff _ p).2 (h _ hi)

theorem OMA.trans_le_aux {D : Type u₂} [Category.{v₂} D] (J : MorphismProperty D)
    [HasSmallObjectArgument.{w} J] :
    transfiniteCompositions.{w} (coproducts.{w} J).pushouts ≤ J.rlp.llp := by
  rw [llp_rlp_of_hasSmallObjectArgument.{w}]
  exact le_retracts _

theorem OMA.llp_le_aux {D : Type u₂} [Category.{v₂} D] (J W : MorphismProperty D)
    [HasSmallObjectArgument.{w} J] [W.IsStableUnderRetracts]
    (h : transfiniteCompositions.{w} (coproducts.{w} J).pushouts ≤ W) : J.rlp.llp ≤ W := by
  rw [llp_rlp_of_hasSmallObjectArgument.{w}]
  exact (retracts_monotone h).trans (retracts_le _)

theorem OMA.solution : type_of% @OMA.S_mo_195711.main := by
  intro C D _ _ _ _ _ L U adj I J hI hJ _ _
  have hI' : (I.strictMap L).rlp = (trivialFibrations C).inverseImage U := by
    rw [OMA.rlp_strictMap_aux adj, hI]
  have hJ' : (J.strictMap L).rlp = (fibrations C).inverseImage U := by
    rw [OMA.rlp_strictMap_aux adj, hJ]
  constructor
  · rintro ⟨M, hW, hF⟩
    refine (OMA.trans_le_aux _).trans ?_
    rw [hJ', ← hF, ← hW, llp_eq_of_wfs (trivialCofibrations D) (fibrations D)]
    exact trivialCofibrations_sub_weakEquivalences D
  · intro h
    have hr : ((weakEquivalences C).inverseImage U).IsStableUnderRetracts :=
      ⟨fun {_ _ _ _ _ _} r hg => MorphismProperty.of_retract (P := weakEquivalences C)
        (r.map U) hg⟩
    have hJW : (J.strictMap L).rlp.llp ≤ (weakEquivalences C).inverseImage U := by
      exact OMA.llp_le_aux _ _ h
    let iF : CategoryWithFibrations D := ⟨(fibrations C).inverseImage U⟩
    let iW : CategoryWithWeakEquivalences D := ⟨(weakEquivalences C).inverseImage U⟩
    let iC: CategoryWithCofibrations D := ⟨(I.strictMap L).rlp.llp⟩
    have eF : fibrations D = (J.strictMap L).rlp := hJ'.symm
    have eT : trivialFibrations D = (I.strictMap L).rlp := hI'.symm
    have eC : cofibrations D = (I.strictMap L).rlp.llp := rfl
    have h2 : (weakEquivalences D).HasTwoOutOfThreeProperty :=
      inferInstanceAs ((weakEquivalences C).inverseImage U).HasTwoOutOfThreeProperty
    have hJC : (J.strictMap L).rlp.llp ≤ (I.strictMap L).rlp.llp := by
      rw [← eF, ← eT]
      exact antitone_llp (trivialFibrations_sub_fibrations D)
    have eTC : trivialCofibrations D = (J.strictMap L).rlp.llp := by
      apply le_antisymm
      · rintro X Y f ⟨hc, hw⟩
        let d := factorizationData (J.strictMap L).rlp.llp (J.strictMap L).rlp f
        have hdw : weakEquivalences D d.i := hJW _ d.hi
        have hpw : weakEquivalences D d.p :=
          (weakEquivalences D).of_precomp d.i d.p hdw (by rw [d.fac]; exact hw)
        have hp : (I.strictMap L).rlp d.p := by
          rw [← eT]
          exact ⟨by rw [eF]; exact d.hp, hpw⟩
        have : HasLiftingProperty f d.p := hc _ hp
        exact MorphismProperty.of_retract (RetractArrow.ofLeftLiftingProperty d.fac) d.hi
      · exact fun _ _ f hf => ⟨hJC _ hf, hJW _ hf⟩
    have w1 : IsWeakFactorizationSystem (cofibrations D) (trivialFibrations D) := by
      rw [eT, eC]
      exact { rlp := rlp_llp_rlp _, llp := rfl }
    have w2 : IsWeakFactorizationSystem (trivialCofibrations D) (fibrations D) := by
      rw [eTC, eF]
      exact { rlp := rlp_llp_rlp _, llp := rfl }
    exact ⟨ModelCategory.mk' D, rfl, rfl⟩
