import OMAStatements.S_mo_308404
import Mathlib

-- ID: mo-308404
-- UTC: 2026-12-22T10:45:24Z
-- SHA: c95549bdd98346c430b15a72b179a088010f4974
-- Model: GPT-6
-- Inner anodyne maps give strict extensions, even with a simplicial parameter.
-- Still needed: extension relative to the endpoints and a product-preserving
-- functorial inner anodyne replacement by quasicategories.
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory SSet
open OMA.S_mo_308404

theorem OMA.partial_1 {X Y Z : SSet.{0}} {u : X ⟶ Y}
    (hu : innerAnodyneExtensions u) [Quasicategory Z] (f : X ⟶ Z) :
    ∃ g : Y ⟶ Z, u ≫ g = f := by
  have : HasLiftingProperty u (terminal.from Z) :=
    hu _ InnerFibration.mem
  have sq : CommSq f u (terminal.from Z) (terminal.from Y) :=
    ⟨Subsingleton.elim _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

theorem OMA.partial_2 {X Y Z : SSet.{0}} {u : X ⟶ Y}
    (hu : innerAnodyneExtensions u) [Quasicategory Z] (K : SSet.{0})
    (f : X ⊗ K ⟶ Z) : ∃ g : Y ⊗ K ⟶ Z, (u ▷ K) ≫ g = f :=
  OMA.partial_1 (hu.whiskerRight K) f

theorem OMA.partial_3 {X Y Z : SSet.{0}} {u : X ⟶ Y}
    (hu : innerAnodyneExtensions u) [Quasicategory Z] (f : X ⟶ Z) :
    ∃ g : Y ⟶ Z, EHomotopic (u ≫ g) f := by
  obtain ⟨g, hg⟩ := OMA.partial_1 hu f
  refine ⟨g, prod.fst ≫ f, ?_, ?_⟩ <;> rw [← Category.assoc, prod.lift_fst, Category.id_comp] <;> try exact hg.symm
