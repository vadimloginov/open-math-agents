import OMAStatements.S_mo_435498
import Mathlib

-- Problem: mo-435498
-- Upstream: https://mathoverflow.net/questions/435498
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_435498

theorem OMA.solution : type_of% @OMA.S_mo_435498.main := by
  constructor
  intro F
  have hc (i : Fin 2) : i = F.middle.1 := by
    have h := congrArg (fun f : Operator.Hom mixed (diagonal.obj twoOnes) => f.base i)
      F.factors
    change (F.left.base i).bind F.right.2 = some i at h
    cases hi : F.left.base i with
    | none => rw [hi] at h; contradiction
    | some j => exact F.inert.2 i j hi
  exact zero_ne_one ((hc 0).trans (hc 1).symm)
