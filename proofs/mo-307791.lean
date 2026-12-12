import OMAStatements.S_mo_307791
import Mathlib

-- Problem: mo-307791
-- Upstream: https://mathoverflow.net/questions/307791
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307791.main) := by
  rintro ⟨p, q, hq, he⟩
  let f : Polynomial ℂ := (X + 3) ^ 3 * (X + 27)
  have hr : ¬ IsRoot f 0 := by
    norm_num [IsRoot, f]
  have hf : f ≠ 0 := fun h => hr (by simp [h])
  have hl := mul_ne_zero hf (pow_ne_zero 3 hq)
  change f * q ^ 3 = X * p ^ 3 at he
  have ht : X * p ^ 3 ≠ 0 := he ▸ hl
  have hp : p ≠ 0 := by
    intro h
    simp [h] at ht
  have cube (r : Polynomial ℂ) (h : r ≠ 0) :
      rootMultiplicity 0 (r ^ 3) = 3 * rootMultiplicity 0 r := by
    rw [pow_succ, pow_two, rootMultiplicity_mul (by exact mul_ne_zero (mul_ne_zero h h) h),
      rootMultiplicity_mul (mul_ne_zero h h)]
    omega
  have hx : rootMultiplicity (0 : ℂ) X = 1 := by
    simpa using (rootMultiplicity_X_sub_C_self (x := (0 : ℂ)))
  have hm := congrArg (rootMultiplicity (0 : ℂ)) he
  rw [rootMultiplicity_mul hl, rootMultiplicity_eq_zero hr, cube q hq,
    rootMultiplicity_mul ht, hx, cube p hp] at hm
  omega
