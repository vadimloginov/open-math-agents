import OMAStatements.S_mo_449424
import Mathlib

-- Problem: mo-449424
-- Upstream: https://mathoverflow.net/questions/449424
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_449424.main := by
  intro X Y _ _
  unfold OMA.S_mo_449424.crossRatio
  refine ⟨?_, ?_, ?_⟩
  · intro x y a b
    refine ⟨?_, ?_, ?_⟩
    · rw [mul_comm (dist x a), mul_comm (dist x b)]
    · rw [dist_comm a x, dist_comm b y, dist_comm a y, dist_comm b x,
        mul_comm (dist y a)]
    · rw [inv_div]
  · intro x y a b d hx hy
    have h := mul_ne_zero (dist_ne_zero.mpr hx) (dist_ne_zero.mpr hy)
    rw [div_mul_div_comm, ← mul_div_mul_left (dist x a * dist y d) (dist x d * dist y a) h]
    congr 1 <;> ring
  · intro f c hc hf x y a b
    simp only [hf]
    rw [mul_mul_mul_comm c (dist x a), mul_mul_mul_comm c (dist x b),
      mul_div_mul_left _ _ (mul_ne_zero hc.ne' hc.ne')]
