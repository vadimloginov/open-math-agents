import OMAStatements.S_mo_306813
import Mathlib

-- Problem: mo-306813
-- Upstream: https://mathoverflow.net/questions/306813
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_306813.main := by
  intro R A _ _ _ _ _ _
  refine ⟨Unitary.conjStarAlgAut R A, fun _ _ => rfl, map_one _,
    Unitary.conjStarAlgAut_mul_apply, ?_, ?_⟩
  · intro u
    rw [Unitary.conjStarAlgAut_symm, Unitary.star_eq_inv]
  · intro u
    rw [Subalgebra.mem_center_iff]
    constructor
    · intro h x
      have hx : (u : A) * x * star (u : A) = x := by
        change Unitary.conjStarAlgAut R A u x = x
        rw [h]
        rfl
      simpa only [mul_assoc, u.property.1, mul_one] using
        congrArg (fun y : A => y * (u : A)) hx.symm
    · intro h
      apply StarAlgEquiv.ext
      intro x
      change (u : A) * x * star (u : A) = x
      rw [← h x, mul_assoc, u.property.2, mul_one]
