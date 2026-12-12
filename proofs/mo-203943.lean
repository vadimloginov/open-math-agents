import OMAStatements.S_mo_203943
import Mathlib

-- Problem: mo-203943
-- Upstream: https://mathoverflow.net/questions/203943
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_203943.main := by
  intro R _
  constructor
  · intro η h
    have act (M : Type) [AddCommGroup M] [Module R M] (m : M) :
        η M m = (η R 1) • m := by
      let f : R →ₗ[R] M :=
        { toFun := fun r => r • m
          map_add' := fun a b => add_smul a b m
          map_smul' := fun a b => mul_smul a b m }
      have e := h R M f 1
      change η M ((1 : R) • m) = (η R 1) • m at e
      rwa [one_smul] at e
    refine ⟨Subring.mem_center_iff.mpr ?_, act⟩
    intro r
    change r • η R 1 = (η R 1) • r
    rw [← map_smul, smul_eq_mul, mul_one, act R r]
  · intro z hz
    let η (M : Type) [AddCommGroup M] [Module R M] : M →ₗ[R] M :=
      { toFun := fun m => z • m
        map_add' := fun a b => smul_add z a b
        map_smul' := by
          intro r m
          change z • (r • m) = r • (z • m)
          rw [← mul_smul, ← mul_smul, Subring.mem_center_iff.mp hz r] }
    refine ⟨η, ?_, mul_one z⟩
    intro M N _ _ _ _ f m
    exact (map_smul f z m).symm
