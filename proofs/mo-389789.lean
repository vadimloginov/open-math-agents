import OMAStatements.S_mo_389789
import Mathlib

-- Problem: mo-389789
-- Upstream: https://mathoverflow.net/questions/389789
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory CategoryTheory.PreGaloisCategory in
theorem OMA.solution : type_of% @OMA.S_mo_389789.main := by
  intro C _ _ F _
  refine ⟨fun {A B} f => autMapHom f.val, ⟨fun f σ => comp_autMap f.val σ, fun A => ?_, fun f g => ?_⟩, ?_⟩
  · ext σ : 1
    exact autMap_unique _ σ σ (by simp)
  · ext σ : 1
    exact autMap_unique _ σ _ (by
      simp only [autMapHom_apply, MonoidHom.comp_apply, PointedGaloisObject.comp_val,
        Category.assoc, comp_autMap]
      rw [← Category.assoc, comp_autMap, Category.assoc])
  · intro t ⟨h1, _, _⟩
    funext A B f
    ext σ : 1
    exact (autMap_unique f.val σ _ (h1 f σ)).symm
