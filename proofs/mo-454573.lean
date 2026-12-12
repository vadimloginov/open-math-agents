import OMAStatements.S_mo_454573
import Mathlib

-- Problem: mo-454573
-- Upstream: https://mathoverflow.net/questions/454573
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_454573.main := by
  intro V hV _
  have h : deriv (OMA.S_mo_454573.gibbs V) =
      fun t => -(OMA.S_mo_454573.gibbs V t * deriv V t) := by
    funext t
    have ht := (hV t).hasDerivAt.neg.exp.deriv
    rw [mul_neg] at ht
    exact ht
  rw [h]
  exact ⟨fun x => add_neg_cancel _, fun x => by rw [deriv.fun_neg, add_neg_cancel]⟩
