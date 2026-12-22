import OMAStatements.S_mo_290917
import Mathlib

-- ID: mo-290917
-- UTC: 2026-12-22T14:58:27Z
-- Source: 58cfa801df1d789a6e2698e426f6689e2cb59a84
-- Upstream: 4eaaacbd5768a5226c1422db33fd834e1d4d20d0
-- Model: GPT-6

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_290917.main := by
  intro A B C _ _ _ f g h η
  constructor
  · intro H k
    exact (h.homEquivOfIsLeftKanExtension η k).bijective
  · intro H
    let lift : ∀ E : Functor.LeftExtension g f, Functor.LeftExtension.mk h η ⟶ E :=
      fun E => StructuredArrow.homMk ((H E.right).2 E.hom).choose
        ((H E.right).2 E.hom).choose_spec
    refine ⟨⟨Limits.IsInitial.ofUniqueHom lift ?_⟩⟩
    intro E u
    apply StructuredArrow.hom_ext
    apply (H E.right).1
    exact (StructuredArrow.w u).trans (StructuredArrow.w (lift E)).symm
