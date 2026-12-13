import OMAStatements.S_mo_49919
import Mathlib

-- Problem: mo-49919
-- Upstream: https://mathoverflow.net/questions/49919
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open CategoryTheory CategoryTheory.Limits Opposite


theorem OMA.solution : type_of% @OMA.S_mo_49919.main := by
  intro C inst Z X Y u v f hf h
  obtain ⟨colim⟩ := h
  have w : f.op ≫ u.op = f.op ≫ v.op := congrArg Quiver.Hom.op hf
  let lim := Cofork.isColimitOfπEquivIsLimitOp f f hf w rfl colim
  let mapped := isLimitForkMapOfIsLimit coyoneda w lim
  exact ⟨_, ⟨mapped⟩, mono_of_isLimit_fork mapped⟩
