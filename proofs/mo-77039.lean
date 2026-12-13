import OMAStatements.S_mo_77039
import Mathlib

-- Problem: mo-77039
-- Upstream: https://mathoverflow.net/questions/77039
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_77039.main := by
  constructor
  · intro G _ h x y
    have selfInv (z : G) : z⁻¹ = z := inv_eq_of_mul_eq_one_right (h z)
    calc
      x * y = (x * y)⁻¹ := (selfInv _).symm
      _ = y * x := by rw [mul_inv_rev, selfInv y, selfInv x]
  · intro A _ h
    exact ⟨AddCommGroup.zmodModule (n := 2) (fun x : A => by rw [two_smul, h])⟩
