import OMAStatements.S_mo_204187
import Mathlib

-- Problem: mo-204187
-- Upstream: https://mathoverflow.net/questions/204187
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_204187.main := by
  intro α f h
  obtain ⟨a, ha⟩ := h {x | x ∉ f x}
  have hdiag : a ∈ f a ↔ a ∉ f a := by
    conv_lhs => rw [ha]
    rfl
  by_cases hm : a ∈ f a
  · exact hdiag.mp hm hm
  · exact hm (hdiag.mpr hm)
