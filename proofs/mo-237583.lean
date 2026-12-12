import OMAStatements.S_mo_237583
import Mathlib

-- Problem: mo-237583
-- Upstream: https://mathoverflow.net/questions/237583
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_237583.main := by
  constructor
  · intro k _ A _ _ _ X Y _ _ _ _ _ _ ha hx hy
    constructor
    intro e
    have h := e.finrank_eq
    simp only [Module.finrank_tensorProduct] at h
    have hp : 0 < Module.finrank k A := by omega
    have ht := Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_right (show 1 < Module.finrank k A from ha) hy)
      (Nat.mul_pos hp hx)
    simp only [one_mul, mul_assoc] at ht h
    exact (ne_of_lt ht) h.symm
  · intro k _ A _ _ X Y _ _ _ _
    exact ⟨TensorProduct.AlgebraTensorModule.distribBaseChange k A X Y,
      fun _ _ _ => rfl⟩
