import OMAStatements.S_mo_110910
import Mathlib

-- Problem: mo-110910
-- Upstream: https://mathoverflow.net/questions/110910
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_110910

namespace OMA.Aux_mo_110910

theorem counter (R K : Type) [Ring R] [Field K] [CharZero K] [Module R K] :
    ¬ (Decomposable R (K × K) ↔
      ∃ k : ℕ, 0 < k ∧ Decomposable R (Reduction R (K × K) 2 k)) := by
  intro h
  have hd : Decomposable R (K × K) := by
    refine ⟨_, _, ?_, ?_, LinearMap.isCompl_range_inl_inr (R := R) (M := K) (M₂ := K)⟩
    · exact (Submodule.ne_bot_iff _).2 ⟨(1, 0), ⟨1, rfl⟩, by simp⟩
    · exact (Submodule.ne_bot_iff _).2 ⟨(0, 1), ⟨1, rfl⟩, by simp⟩
  obtain ⟨k, _, U, _, hu, _, _⟩ := h.mp hd
  have : Subsingleton (Reduction R (K × K) 2 k) := by
    apply Submodule.Quotient.subsingleton_iff.mpr
    apply eq_top_iff.mpr
    rintro ⟨x, y⟩ _
    refine ⟨(x / 2 ^ k, y / 2 ^ k), ?_⟩
    change (2 ^ k : ℕ) • (x / 2 ^ k, y / 2 ^ k) = (x, y)
    ext <;> simp [nsmul_eq_mul, mul_div_cancel₀]
  obtain ⟨x, _, hx⟩ := (Submodule.ne_bot_iff U).1 hu
  exact hx (Subsingleton.elim _ _)

end OMA.Aux_mo_110910

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_110910.main) := by
  intro h
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let := Module.compHom ℚ_[2] (MonoidAlgebra.lift ℤ_[2] ℚ_[2] Unit 1).toRingHom
  exact OMA.Aux_mo_110910.counter (MonoidAlgebra ℤ_[2] Unit) ℚ_[2]
    (h 2 Unit (ℚ_[2] × ℚ_[2])).1
