import OMAStatements.S_mo_284277
import Mathlib

-- Problem: mo-284277
-- Upstream: https://mathoverflow.net/questions/284277
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_284277.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n r u v
    constructor
    · intro i
      rw [norm_smul, Circle.norm_coe, one_mul, v.2.1 i]
    · intro i j hij
      rw [inner_smul_left, inner_smul_right, v.2.2 hij, mul_zero, mul_zero]
  · intro n r hr u v h
    let i : Fin r := ⟨0, hr⟩
    apply Subtype.ext
    change (u : ℂ) = 1
    apply smul_left_injective ℂ (v.2.ne_zero i)
    exact (congrFun h i).trans (one_smul ℂ (v.1 i)).symm
  · intro n
    refine ⟨{
      toFun := fun v => ⟨v.1 0, by
        rw [Metric.mem_sphere, dist_zero_right, v.2.1]⟩
      invFun := fun x => ⟨fun _ => x.1, by
        refine ⟨fun _ => ?_, fun i j h => (h (Subsingleton.elim i j)).elim⟩
        simpa only [Metric.mem_sphere, dist_zero_right] using x.2⟩
      left_inv := by
        intro v
        apply Subtype.ext
        funext i
        exact congrArg v.1 (Subsingleton.elim 0 i)
      right_inv := fun _ => rfl
    }, fun _ _ => rfl⟩
