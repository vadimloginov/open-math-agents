import OMAStatements.S_mo_345287
import Mathlib

-- Problem: mo-345287
-- Upstream: https://mathoverflow.net/questions/345287
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_345287.main) := by
  intro hinj
  have hne : (1 : ℂˣ) ≠ -1 := by
    intro h
    have hc := congrArg (fun u : ℂˣ => (u : ℂ)) h
    norm_num at hc
  have h := hinj (a₁ := Finsupp.single (1 : ℂˣ) (1 : ℤ))
    (a₂ := Finsupp.single (-1 : ℂˣ) (1 : ℤ)) (by simp [OMA.S_mo_345287.ccMap])
  have he := DFunLike.congr_fun h (1 : ℂˣ)
  simp [hne] at he
