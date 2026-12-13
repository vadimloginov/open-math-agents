import OMAStatements.S_mo_347668
import Mathlib

-- Problem: mo-347668
-- Upstream: https://mathoverflow.net/questions/347668
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_347668 in
theorem OMA.solution : type_of% @OMA.S_mo_347668.main := by
  constructor
  · intro V M _ _
    exact ⟨{
      toFun := fun f => LinearMap.pi f
      invFun := fun g x => (LinearMap.proj x).comp g
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
    }⟩
  · intro u v q p δq δp
    refine ⟨?_, ⟨rfl, ?_⟩, ?_⟩
    · simp [angMomComoment, angMomGradQ, angMomGradP, dot, cross]
      ring
    · funext i
      fin_cases i <;> simp [angMomGradQ, cross] <;> ring
    · simp [poissonBracket, angMomComoment, angMomGradQ, angMomGradP, dot, cross]
      ring
