import OMAStatements.S_mo_479589
import Mathlib

-- Problem: mo-479589
-- Upstream: https://mathoverflow.net/questions/479589
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_479589.main := by
  constructor
  · intro G X _ _
    constructor
    · intro hinj g x hx
      exact congrArg Prod.fst (hinj (a₁ := (g, x)) (a₂ := (1, x))
        (Prod.ext (hx.trans (one_smul G x).symm) rfl))
    · intro h
      rintro ⟨g, x⟩ ⟨k, y⟩ he
      obtain rfl : x = y := congrArg Prod.snd he
      have hs : g • x = k • x := congrArg Prod.fst he
      have hk := h (k⁻¹ * g) x (by rw [mul_smul, hs, inv_smul_smul])
      exact Prod.ext (inv_mul_eq_one.mp hk).symm rfl
  · intro G _
    constructor
    · intro hinj
      constructor
      intro g k
      have he : (g, PUnit.unit) = (k, PUnit.unit) := hinj rfl
      exact congrArg Prod.fst he
    · intro h _ _ _
      exact Subsingleton.elim _ _
