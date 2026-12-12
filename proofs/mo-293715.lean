import OMAStatements.S_mo_293715
import Mathlib

-- Problem: mo-293715
-- Upstream: https://mathoverflow.net/questions/293715
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_293715.main := by
  intro M inst
  constructor
  · intro h x
    obtain ⟨⟨a, y⟩, hy⟩ := h.2 (x, 1)
    change (a, a * y) = (x, 1) at hy
    obtain ⟨rfl, hxy⟩ := Prod.mk.inj hy
    refine ⟨y, hxy, ?_⟩
    have heq : (a, y * a) = (a, 1) := by
      apply h.1
      change (a, a * (y * a)) = (a, a * 1)
      rw [← mul_assoc, hxy, one_mul, mul_one]
    exact (Prod.mk.inj heq).2
  · intro h
    constructor
    · rintro ⟨a, b⟩ ⟨c, d⟩ heq
      change (a, a * b) = (c, c * d) at heq
      obtain ⟨rfl, hab⟩ := Prod.mk.inj heq
      obtain ⟨y, _, hya⟩ := h a
      have hbd := congrArg (fun z => y * z) hab
      change y * (a * b) = y * (a * d) at hbd
      rw [← mul_assoc, ← mul_assoc, hya, one_mul, one_mul] at hbd
      rw [hbd]
    · rintro ⟨a, b⟩
      obtain ⟨y, hay, _⟩ := h a
      refine ⟨(a, y * b), ?_⟩
      change (a, a * (y * b)) = (a, b)
      rw [← mul_assoc, hay, one_mul]
