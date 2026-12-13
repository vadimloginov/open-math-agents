import OMAStatements.S_mo_34766
import Mathlib

-- Problem: mo-34766
-- Upstream: https://mathoverflow.net/questions/34766
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_34766.main := by
  intro G inst
  constructor
  · constructor
    · intro comm
      refine ⟨{ toFun := fun p => p.1 * p.2
                map_one' := one_mul _
                map_mul' := ?_ }, fun _ => rfl⟩
      rintro ⟨a, b⟩ ⟨c, d⟩
      change a * c * (b * d) = a * b * (c * d)
      rw [mul_assoc, ← mul_assoc c, comm c b, mul_assoc b, mul_assoc a b]
    · rintro ⟨m, hm⟩ x y
      have h := m.map_mul (1, y) (x, 1)
      simpa [hm] using h
  · constructor
    · intro comm
      refine ⟨{ toFun := fun x => x⁻¹
                map_one' := inv_one
                map_mul' := ?_ }, fun _ => rfl⟩
      intro x y
      exact (mul_inv_rev x y).trans (comm _ _)
    · rintro ⟨i, hi⟩ x y
      have h := i.map_mul x y
      rw [hi, hi, hi, ← mul_inv_rev] at h
      exact inv_injective h
