import OMAStatements.S_mo_360295
import Mathlib

-- Problem: mo-360295
-- Upstream: https://mathoverflow.net/questions/360295
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_360295.main := by
  let c : FreeGroup Bool := FreeGroup.of true * FreeGroup.of false *
    (FreeGroup.of true)⁻¹ * (FreeGroup.of false)⁻¹
  refine ⟨fun i => if i = 0 then c else 1, fun _ => 1, 0, ?_, ?_, ?_⟩
  · intro k
    funext i
    simp [OMA.S_mo_360295.pull₀]
  · intro w
    funext i
    by_cases hi : i = 0
    · simp [OMA.S_mo_360295.pull₁, OMA.S_mo_360295.delta, hi, c]
    · simp [OMA.S_mo_360295.pull₁, OMA.S_mo_360295.delta, hi]
  · intro hc
    have h1 : c = 1 := by
      simpa [OMA.S_mo_360295.loop] using hc
    have h2 := congrArg (FreeGroup.lift (fun b : Bool =>
      cond b (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) (Equiv.swap 1 2))) h1
    simp only [c, map_mul, map_inv, map_one, FreeGroup.lift_apply_of, cond_true, cond_false] at h2
    have h3 := congrArg (fun p : Equiv.Perm (Fin 3) => p 0) h2
    revert h3
    decide
