import OMAStatements.S_mo_187811
import Mathlib

-- Problem: mo-187811
-- Upstream: https://mathoverflow.net/questions/187811
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_187811.main := by
  intro α m h ω w hw hdw y z u
  let f : ℂ → ℂ := fun t => Complex.exp (-α * t)
  have hf (t : ℂ) : HasDerivAt f (f t * -α) t := by
    simpa [f] using ((hasDerivAt_id' t).const_mul (-α)).cexp
  have hy : deriv y = fun t => deriv w (f t) * (f t * -α) := by
    funext t
    exact ((hw (f t)).hasDerivAt.comp t (hf t)).deriv
  have h₂ := (((hdw (f z)).hasDerivAt.comp z (hf z)).mul
    ((hf z).mul_const (-α))).deriv
  rw [hy]
  change deriv (fun t => deriv w (f t) * (f t * -α)) z = _ at h₂
  rw [h₂]
  dsimp only [y, u, f, Function.comp_apply]
  ring
