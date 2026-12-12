import OMAStatements.S_mo_460455
import Mathlib

-- Problem: mo-460455
-- Upstream: https://mathoverflow.net/questions/460455
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_460455.main := by
  constructor
  · intro A _ _ u a
    exact spectrum.units_conjugate (u := u)
  · intro H _ _ u J
    let V : H ≃ₛₗᵢ[starRingEnd ℂ] H := J.trans u
    exact ⟨V.trans V, fun _ => rfl⟩
