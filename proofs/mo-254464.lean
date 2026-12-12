import OMAStatements.S_mo_254464
import Mathlib

-- Problem: mo-254464
-- Upstream: https://mathoverflow.net/questions/254464
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_254464.main := by
  intro C _ _ _
  constructor
  · intro h X
    let _ := h X
    refine ⟨⟨⟨inv (prod.fst : X ⨯ ⊥_ C ⟶ X) ≫ prod.snd⟩, ?_⟩⟩
    intro f
    have e : prod.lift (𝟙 X) f = inv (prod.fst : X ⨯ ⊥_ C ⟶ X) := by
      apply (cancel_mono (prod.fst : X ⨯ ⊥_ C ⟶ X)).mp
      rw [prod.lift_fst, IsIso.inv_hom_id]
    exact (prod.lift_snd (𝟙 X) f).symm.trans (congrArg (· ≫ prod.snd) e)
  · intro h X f
    let _ := h X
    refine ⟨⟨initial.to X, ?_, initial.hom_ext _ _⟩⟩
    have e : prod.lift (𝟙 X) f = f ≫ inv (prod.snd : X ⨯ ⊥_ C ⟶ ⊥_ C) := by
      apply (cancel_mono (prod.snd : X ⨯ ⊥_ C ⟶ ⊥_ C)).mp
      rw [prod.lift_snd, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [initial.hom_ext (initial.to X) (inv (prod.snd : X ⨯ ⊥_ C ⟶ ⊥_ C) ≫ prod.fst),
      ← Category.assoc, ← e, prod.lift_fst]
