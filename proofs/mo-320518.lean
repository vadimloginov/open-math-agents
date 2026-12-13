import OMAStatements.S_mo_320518
import Mathlib

-- Problem: mo-320518
-- Upstream: https://mathoverflow.net/questions/320518
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped Matrix


theorem OMA.solution : type_of% @OMA.S_mo_320518.main := by
  intro R _ n A J h B
  have ha : A ∈ Matrix.symplecticGroup (Fin n) R := SymplecticGroup.mem_iff'.mpr h
  let g : Matrix.symplecticGroup (Fin n) R := ⟨A, ha⟩
  exact ⟨SymplecticGroup.symplectic_det ha,
    congrArg Subtype.val (inv_mul_cancel g),
    congrArg Subtype.val (mul_inv_cancel g),
    SymplecticGroup.mem_iff.mp ha,
    SymplecticGroup.mem_iff'.mp (g⁻¹).property⟩
