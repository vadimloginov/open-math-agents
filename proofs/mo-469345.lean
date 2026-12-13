import OMAStatements.S_mo_469345
import Mathlib

-- Problem: mo-469345
-- Upstream: https://mathoverflow.net/questions/469345
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_469345.main := by
  intro G _ H
  refine ⟨{
    toFun := fun p => (p.1, p.1⁻¹ * p.2)
    invFun := fun p => (p.1, p.1 * p.2)
    left_inv := by intro p; simp
    right_inv := by intro p; simp
    map_mul' := by
      intro p q
      apply Prod.ext
      · rfl
      · change (p.1 * q.1)⁻¹ * (p.2 * q.2) = (p.1⁻¹ * p.2) * (q.1⁻¹ * q.2)
        rw [mul_inv_rev]
        ac_rfl
  }, fun _ _ => rfl, ?_⟩
  intro h g g'
  apply Prod.ext
  · rfl
  · change ((h : G) * g)⁻¹ * ((h : G) * g') = g⁻¹ * g'
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
