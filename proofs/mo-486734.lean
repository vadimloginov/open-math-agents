import OMAStatements.S_mo_486734
import Mathlib

-- Problem: mo-486734
-- Upstream: https://mathoverflow.net/questions/486734
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory MonoidalCategory OMA.S_mo_486734

theorem OMA.solution : type_of% @OMA.S_mo_486734.main := by
  intro C _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X Y X' Y' f g h k
    unfold tensorator
    rw [Category.assoc, tensorHom_comp_tensorHom]
  · intro X Y Z f g h
    unfold tensorator
    rw [← whiskerRight_comp_tensorHom, Category.assoc, Category.assoc,
      associator_naturality, unitors_inv_equal, triangle_assoc_comp_right_inv_assoc,
      whiskerLeft_comp_tensorHom]
    rw [unitors_inv_equal]
  · intro X f
    unfold tensorator
    rw [Category.assoc, id_tensorHom, leftUnitor_naturality, Iso.inv_hom_id_assoc]
  · intro X f
    unfold tensorator
    rw [Category.assoc, tensorHom_id, rightUnitor_naturality, unitors_inv_equal,
      Iso.inv_hom_id_assoc]
