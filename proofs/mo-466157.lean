import OMAStatements.S_mo_466157
import Mathlib

-- Problem: mo-466157
-- Upstream: https://mathoverflow.net/questions/466157
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_466157.main := by
  constructor
  · intro R _ n A
    exact Matrix.isUnit_iff_isUnit_det A
  · intro R _ I n
    let f := Matrix.GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)
    refine ⟨f.ker, inferInstance, fun X => ?_⟩
    rw [MonoidHom.mem_ker, ← map_one f, Units.ext_iff, ← Matrix.ext_iff]
    exact forall_congr' fun i => forall_congr' fun j => Ideal.Quotient.eq
