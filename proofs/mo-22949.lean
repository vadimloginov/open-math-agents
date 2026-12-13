import OMAStatements.S_mo_22949
import Mathlib

-- Problem: mo-22949
-- Upstream: https://mathoverflow.net/questions/22949
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_22949

theorem OMA.solution : type_of% @OMA.S_mo_22949.main := by
  intro k _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g X h
    refine ⟨?_, Matrix.det_units_conj g X⟩
    change Matrix.trace X = 0 at h
    change Matrix.trace (Ad g X) = 0
    exact (Matrix.trace_units_conj g X).trans h
  · intro g h X
    simp only [Ad, mul_inv_rev, Units.val_mul, mul_assoc]
  · intro g c X Y
    simp only [Ad, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  · intro g
    rw [Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
    constructor
    · intro h
      refine Matrix.mem_range_scalar_of_commute_single fun i j hij => ?_
      have he := h (Matrix.single i j 1) (Matrix.trace_single_eq_of_ne i j (1 : k) hij)
      unfold Ad at he
      have hh := congrArg (fun A : Matrix (Fin 2) (Fin 2) k => A * g.val) he
      simp only [mul_assoc, Units.inv_mul, mul_one] at hh
      exact hh.symm
    · rintro ⟨a, ha⟩ X _
      unfold Ad
      rw [← ha, Matrix.scalar_comm a (Commute.all _), ha, mul_assoc, Units.mul_inv, mul_one]
