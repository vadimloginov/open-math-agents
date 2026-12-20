import OMAStatements.S_mo_296792
import Mathlib

-- Problem: mo-296792
-- Upstream: https://mathoverflow.net/questions/296792
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open CategoryTheory AlgebraicGeometry


theorem OMA.solution : type_of% @OMA.S_mo_296792.main := by
  intro X J _ A H B R inc res alg hol hcomp halg hhol hres
  have hpre : QuasiIso (inc ≫ res) := by
    rw [HomologicalComplex.quasiIso_iff_evaluation]
    intro U
    have h1 := halg U
    have h2 := hhol U
    have h3 := hres U
    subst hcomp
    rw [Functor.map_comp] at h1 ⊢
    have : QuasiIso ((((evaluation X.affineOpensᵒᵖ (ModuleCat.{0} ℂ)).obj U).mapHomologicalComplex
      (ComplexShape.up ℕ)).map inc) := (quasiIso_iff_comp_right _ _).1 h1
    infer_instance
  infer_instance
