import OMAStatements.S_mo_268347
import Mathlib

-- Problem: mo-268347
-- Upstream: https://mathoverflow.net/questions/268347
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_268347 in
theorem OMA.solution : type_of% @OMA.S_mo_268347.main := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hc : Continuous chi := cyclotomicCharacter.continuous 5 ℚ (AlgebraicClosure ℚ)
  have hv : Continuous fun g => (chi g).val := Units.continuous_val.comp hc
  refine ⟨hc, fun n => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, isConnected_singleton⟩
  · simp [rho]
  · intro g h; simp [rho, mul_pow]
  · unfold rho
    exact continuous_pi fun i => continuous_pi fun j => by
      simp only [Matrix.scalar_apply, Matrix.diagonal_apply]
      split_ifs
      · exact hv.pow n
      · exact continuous_const
  · ext A; constructor
    · rintro ⟨g, rfl⟩
      simp only [normalized, rho, Set.mem_singleton_iff, ← map_mul, ← mul_pow, Units.inv_mul,
        one_pow, map_one]
    · rintro rfl; exact ⟨1, by simp [normalized, rho]⟩
  · intro g
    simp only [rhoMod, pow_one]
    rw [← map_one (Matrix.scalar (Fin 4) : ZMod 5 →+* _)]
    exact Matrix.scalar_inj
  · intro g
    simp only [rhoMod, pow_one]
    rw [map_pow, ZMod.pow_card]
