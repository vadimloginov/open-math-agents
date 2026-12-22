import OMAStatements.S_mo_498817
import Mathlib

-- mo-498817
-- UTC: 2026-12-22T11:58:18Z
-- Source: 72edc9aee3e193c18a9a0524cc674e3a6a650e05
-- Model: GPT-6
-- For an affine atlas a failure of flatness is already witnessed by a finite
-- ideal on the atlas. It remains to construct a groupoid and a module for
-- which the obstruction survives while all global tests are injective.
open CategoryTheory AlgebraicGeometry Opposite OMA.S_mo_498817
universe u

theorem OMA.partial_1 {G : Diagram.{u}} {A : CommRingCat.{u}}
    (p : G ⋙ Grpd.objects ≅ yoneda.obj (Spec A)) (M : QC G)
    (x : Point G A) (hx : p.hom.app (op (Spec A)) x = 𝟙 (Spec A))
    (bad : ∃ (B : CommRingCat.{u}) (y : Point G B), ¬ Module.Flat B (M.val y)) :
    ∃ I : Ideal A, I.FG ∧ ¬ Function.Injective (I.subtype.rTensor (M.val x)) := by
  by_contra! h
  have : Module.Flat A (M.val x) :=
    Module.Flat.iff_rTensor_injective.mpr fun I hi => h I hi
  obtain ⟨B, y, hy⟩ := bad
  obtain ⟨f, hf⟩ := Spec.map_surjective (p.hom.app (op (Spec B)) y)
  have he : (change G f).obj x = y := by
    apply (p.app (op (Spec B))).toEquiv.injective
    change p.hom.app _ ((G ⋙ Grpd.objects).map (Spec.map f).op x) = _
    refine (ConcreteCategory.congr_hom (p.hom.naturality (Spec.map f).op) x).trans ?_
    change Spec.map f ≫ p.hom.app _ x = p.hom.app _ y
    exact (congrArg (fun t : Spec A ⟶ Spec A => Spec.map f ≫ t) hx).trans
      ((Category.comp_id _).trans hf)
  let := f.hom.toAlgebra
  let : Module A (M.val y) := Module.compHom (M.val y) f.hom
  let : IsScalarTower A B (M.val y) := IsScalarTower.of_compHom A B (M.val y)
  exact hy (Module.Flat.isBaseChange A B (M.val x) (M.val y)
    (f := (M.res f (eqToHom he)).hom) (M.cartesian f (eqToHom he)))
