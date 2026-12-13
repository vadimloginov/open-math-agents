import OMAStatements.S_mo_506809
import Mathlib

-- Problem: mo-506809
-- Upstream: https://mathoverflow.net/questions/506809
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_506809.main := by
  intro R _ _ _ _ A B C hAB hBC
  rintro ⟨E, hfix, hmul, hstar, hnorm⟩
  let i : B →ₗ[ℂ] C :=
    { toFun := fun b => ⟨b.1, hBC b.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ⟨E.comp i, hfix, fun a b t => hmul a b (i t),
    fun t => hstar (i t), fun t => hnorm (i t)⟩
