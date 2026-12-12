import OMAStatements.S_mo_364550
import Mathlib

-- Problem: mo-364550
-- Upstream: https://mathoverflow.net/questions/364550
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open CategoryTheory


theorem OMA.solution : type_of% @OMA.S_mo_364550.main := by
  intro C inst U A a f ha h
  have hf : f ≫ a = 𝟙 A := by
    apply (cancel_epi a).mp
    rw [← Category.assoc, h, Category.id_comp, Category.comp_id]
  exact ⟨⟨⟨f, h, hf⟩⟩, hf⟩
