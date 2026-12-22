import OMAStatements.S_mo_230079
import Mathlib
-- ID: mo-230079
-- UTC: 2026-12-22T11:44:08Z
-- SHA: 674798f3aa9bfc2d8ea1d7eb75a6bae867c37c8b
-- Model: GPT-6
-- It remains to construct nonflat derived equivalent algebras and rule out
-- every strict action with the required generation and endomorphism properties.
open CategoryTheory CategoryTheory.Limits DerivedCategory OMA.S_mo_230079
open scoped ModuleCat.Algebra

set_option backward.isDefEq.respectTransparency false in
theorem OMA.partial_1 {C : Type 1} [Category.{0} C] [Abelian C] [HasDerivedCategory.{1} C]
    (P : C) [Projective P] (n : ℤ) (hn : n ≠ 0)
    (f : (singleFunctor C 0).obj P ⟶ ((singleFunctor C 0).obj P)⟦n⟧) : f = 0 := by
  rw [← cancel_mono (((singleFunctors C).shiftIso n (-n) 0 (by omega)).hom.app P), zero_comp]
  rcases lt_or_gt_of_ne hn with h | h
  · exact (subsingleton_hom_of_isStrictlyLE_of_isStrictlyGE
      ((CochainComplex.singleFunctor C 0).obj P)
      ((CochainComplex.singleFunctor C (-n)).obj P) 0 (-n) (by omega)).elim _ _
  · apply from_singleFunctor_obj_eq_zero_of_projective
      (L := (CochainComplex.singleFunctor C (-n)).obj P) (n := -n) _ (by omega)

set_option backward.isDefEq.respectTransparency false in
theorem OMA.partial_2 {k R S : Type} [CommRing k] [Ring R] [Ring S]
    [Algebra k R] [Algebra k S] :
    letI := HasDerivedCategory.standard (RightMod R)
    letI := HasDerivedCategory.standard (RightMod S)
    ∀ (e : DerivedCategory (RightMod R) ≌ DerivedCategory (RightMod S))
      [e.functor.CommShift ℤ] [e.functor.Additive]
      (P : RightMod R) [Projective P] (a : R ≃ End P)
      (X : CochainComplex (RightMod S) ℤ) (ρ : R →ₐ[k] End X)
      (b : Q.obj X ≅ e.functor.obj ((singleFunctor (RightMod R) 0).obj P)),
      (∀ r, Q.map (ρ r) = b.hom ≫ e.functor.map ((singleFunctor (RightMod R) 0).map (a r)) ≫ b.inv) →
      GeneratesPerfects (Q.obj X) → HasTensorEquivalence k R S := by
  let := HasDerivedCategory.standard (RightMod R)
  let := HasDerivedCategory.standard (RightMod S)
  intro e _ _ P _ a X ρ b h hg
  refine ⟨X, ρ, ?_, ?_, hg⟩
  · let F := singleFunctor (RightMod R) 0
    let u := a.trans (((Functor.FullyFaithful.ofFullyFaithful F).homEquiv).trans
      (((Functor.FullyFaithful.ofFullyFaithful e.functor).homEquiv).trans (Iso.homCongr b.symm b.symm)))
    rw [show (fun r => Q.map (ρ r)) = u from funext h]
    exact u.bijective
  · intro n hn f
    let c := (shiftFunctor _ n).mapIso b ≪≫ (e.functor.commShiftIso n).symm.app _
    rw [← cancel_epi b.inv, ← cancel_mono c.hom, comp_zero, zero_comp]
    obtain ⟨g, hg'⟩ := e.functor.map_surjective ((b.inv ≫ f) ≫ c.hom)
    rw [← hg', OMA.partial_1 P n hn g, e.functor.map_zero]
