import OMAStatements.S_mo_219450
import Mathlib

-- Problem: mo-219450
-- Upstream: https://mathoverflow.net/questions/219450
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_219450

theorem OMA.solution : type_of% @OMA.S_mo_219450.main := by
  intro R _ _ F _ _
  let T := transposeMap R F
  have inv (u : F →ₗ[R] F →ₗ[R] R) : T (T u) = u := by
    ext x y
    rfl
  have half (u : F →ₗ[R] F →ₗ[R] R) : ⅟(2 : R) • (u + u) = u := by
    rw [← two_smul R, smul_smul, invOf_mul_self, one_smul]
  have parts (u : F →ₗ[R] F →ₗ[R] R) :
      ⅟(2 : R) • (u + T u) ∈ symSubmodule R F ∧
      ⅟(2 : R) • (u - T u) ∈ skewSubmodule R F ∧
      ⅟(2 : R) • (u + T u) + ⅟(2 : R) • (u - T u) = u := by
    refine ⟨?_, ?_, ?_⟩
    · change T _ = _
      rw [map_smul, map_add, inv, add_comm (T u)]
    · change T _ = -_
      rw [map_smul, map_sub T u (T u), inv, ← smul_neg (⅟(2 : R)) (u - T u), neg_sub u (T u)]
    · rw [← smul_add, show u + T u + (u - T u) = u + u by abel, half]
  refine ⟨LinearMap.ext inv, ⟨?_, ?_⟩, parts⟩
  · rw [Submodule.disjoint_def]
    intro u hs ha
    change T u = u at hs
    change T u = -u at ha
    rw [← half u, show u + u = 0 from eq_neg_iff_add_eq_zero.mp (hs.symm.trans ha), smul_zero]
  · rw [codisjoint_iff_le_sup]
    intro u _
    obtain ⟨hs, ha, he⟩ := parts u
    exact Submodule.mem_sup.mpr ⟨_, hs, _, ha, he⟩
