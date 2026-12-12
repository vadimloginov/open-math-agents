import OMAStatements.S_mo_237129
import Mathlib

-- Problem: mo-237129
-- Upstream: https://mathoverflow.net/questions/237129
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_237129.main := by
  intro A _ _ _ _ _ p hp hs γ
  have powp (n : ℕ) : p ^ (n + 1) = p := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ih, hp]
  have formula (z : ℂ) :
      NormedSpace.exp (z • p) = 1 + (Complex.exp z - 1) • p := by
    have h := (hasSum_nat_add_iff' 1).mpr (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) z)
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]
    apply HasSum.tsum_eq
    rw [← hasSum_nat_add_iff' 1]
    simpa [smul_pow, powp, smul_smul] using h.smul_const p
  have add (s t : ℝ) : γ (s + t) = γ s * γ t := by
    dsimp [γ]
    rw [Complex.ofReal_add, mul_add, add_smul]
    let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
    exact NormedSpace.exp_add_of_commute (((Commute.refl p).smul_left _).smul_right _)
  have zero : γ 0 = 1 := by simp [γ]
  refine ⟨fun t => formula _, add, zero, ?_, ?_⟩
  · simp [γ, formula, Complex.exp_two_pi_mul_I]
  · intro t
    have rev : star (γ t) = γ (-t) := by
      simp [γ, formula, star_smul, hs, map_ofNat, ← Complex.exp_conj]
    rw [rev, ← add, ← add, neg_add_cancel, add_neg_cancel, zero]
    exact ⟨rfl, rfl⟩
