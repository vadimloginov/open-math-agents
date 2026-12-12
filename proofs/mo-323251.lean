import OMAStatements.S_mo_323251
import Mathlib

-- Problem: mo-323251
-- Upstream: https://mathoverflow.net/questions/323251
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323251.main) := by
  intro h
  have d : deriv (id : ℝ → ℝ) = fun _ => 1 := by
    funext x
    exact (hasDerivAt_id x).deriv
  have e : deriv (fun _ : ℝ => (1 : ℝ)) = fun _ => 0 := by
    funext x
    simp
  have bad := h id id differentiable_id rfl differentiable_id
    (by rw [d]; exact differentiable_const _)
    (by rw [d, e]; exact differentiable_const _)
  have c : OMA.S_mo_323251.covDeriv2 id id = fun x => -x := by
    funext x
    change deriv (deriv (id : ℝ → ℝ)) x - x * deriv id x = -x
    simp [d, e]
  have n : deriv (fun x : ℝ => -x) 0 = -1 := (hasDerivAt_id (0 : ℝ)).neg.deriv
  simp [OMA.S_mo_323251.covDeriv3, c, n, d, e] at bad
