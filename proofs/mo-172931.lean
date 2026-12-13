import OMAStatements.S_mo_172931
import Mathlib

-- Problem: mo-172931
-- Upstream: https://mathoverflow.net/questions/172931
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_172931.main := by
  intro E _ _ _ _ _ hdim U hU hconn ω hω s hs hw p hp q hq
  refine hU.is_const_of_fderiv_eq_zero hconn hs ?_ hp hq
  intro a ha
  change fderiv ℝ s a = 0
  apply ContinuousLinearMap.ext
  intro x
  change fderiv ℝ s a x = 0
  by_contra hx
  let L : E →ₗ[ℝ] ℝ := (ω a).toMultilinearMap.toLinearMap ![x, 0] 1
  let F := (fderiv ℝ s a).toLinearMap.prod L
  have hinj : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro y hy
    have dy : fderiv ℝ s a y = 0 := congrArg Prod.fst hy
    have ly : L y = 0 := congrArg Prod.snd hy
    change ω a (Function.update ![x, 0] 1 y) = 0 at ly
    have he : Function.update ![x, 0] 1 y = ![x, y] := by
      funext i
      fin_cases i <;> simp
    rw [he] at ly
    apply hω a ha y
    intro z
    have h := hw a ha x y z
    rw [dy, ly, zero_mul, mul_zero, add_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hx
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  rw [← Module.finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex,
    Module.finrank_prod, Module.finrank_self] at h
  omega
