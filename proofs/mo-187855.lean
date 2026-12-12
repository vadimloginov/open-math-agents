import OMAStatements.S_mo_187855
import Mathlib

-- Problem: mo-187855
-- Upstream: https://mathoverflow.net/questions/187855
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_187855.main := by
  intro f g x hf hg hf' hg'
  have hw : deriv (OMA.S_mo_187855.wronskian f g) x =
      f x * deriv (deriv g) x - deriv (deriv f) x * g x := by
    exact ((hf.hasDerivAt.mul hg'.hasDerivAt).sub
      (hf'.hasDerivAt.mul hg.hasDerivAt)).deriv.trans (by ring)
  refine ⟨?_, ?_, hw, ?_⟩
  · unfold OMA.S_mo_187855.wronskian
    ring
  · unfold OMA.S_mo_187855.wronskian
    ring
  · intro p q h₁ h₂
    rw [hw]
    unfold OMA.S_mo_187855.wronskian
    linear_combination f x * h₂ - g x * h₁
