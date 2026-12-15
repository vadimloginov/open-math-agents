import OMAStatements.S_mo_426670
import Mathlib

-- Problem: mo-426670
-- Upstream: https://mathoverflow.net/questions/426670
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Matrix Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_426670.main := by
  intro m n k A S U V B _ P q hq hlt rows y x hx z hz C hC hinit
  have fixed : P *ᵥ (y - A *ᵥ x) = 0 := by
    unfold P OMA.S_mo_426670.precond
    simp only [← mulVec_mulVec, hx, mulVec_zero]
  let M := (1 - P * A : Matrix (Fin n) (Fin n) ℝ)
  have step (r : ℕ) : z (r+1) - x = M *ᵥ (z r - x) := by
    unfold M
    rw [hz, sub_mulVec, one_mulVec, ← mulVec_mulVec, mulVec_sub A,
      mulVec_sub P, mulVec_sub P]
    rw [mulVec_sub] at fixed
    rw [sub_eq_zero.mp fixed]
    abel
  have bound : ∀ r i, |z r i - x i| ≤ q ^ r * C := by
    intro r
    induction r with
    | zero => simpa using hinit
    | succ r ih =>
      intro i
      change |(z (r+1) - x) i| ≤ _
      rw [step]
      change |∑ j, M i j * (z r j - x j)| ≤ _
      calc
        _ ≤ ∑ j, |M i j * (z r j - x j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, |M i j| * (q ^ r * C) := by
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (ih j) (abs_nonneg _)
        _ ≤ q * (q ^ r * C) := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (rows i) (mul_nonneg (pow_nonneg hq _) hC)
        _ = _ := by rw [pow_succ', mul_assoc]
  refine ⟨bound, tendsto_pi_nhds.mpr fun i => ?_⟩
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one hq hlt).mul_const C
  rw [zero_mul] at lim
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun _ => dist_nonneg) (fun r => by simpa only [Real.dist_eq] using bound r i)
