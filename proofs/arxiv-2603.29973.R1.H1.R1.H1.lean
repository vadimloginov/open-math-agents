import OMAReductions.R_arxiv_2603_29973_R1_H1_R1
import Mathlib

-- Step arxiv-2603.29973.R1.H1.R1.H1: hypothesis H1 of reduction arxiv-2603.29973.R1.H1.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_arxiv_2603_29973


namespace OMA.AuxStep
open Polynomial

lemma shift (p : ℤ[X]) (B : ℝ)
    (h : ∀ i : ℕ, |(p.coeff i : ℝ)| * 3 ^ i ≤ B) :
    ∀ i : ℕ, |((p * X).coeff i : ℝ)| * 3 ^ i ≤ B * 3 := by
  intro i
  cases i with
  | zero =>
    have hb := (show 0 ≤ |(p.coeff 0 : ℝ)| * 3 ^ 0 by positivity).trans (h 0)
    rw [coeff_mul_X_zero, Int.cast_zero, abs_zero, zero_mul]
    positivity
  | succ i =>
    rw [coeff_mul_X, pow_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h i) (by norm_num)

lemma bound (n : ℕ) :
    ∀ i : ℕ, |(((X ^ 2 + X + C (-12) : ℤ[X]) ^ n).coeff i : ℝ)| * 3 ^ i ≤ 24 ^ n := by
  induction n with
  | zero =>
    intro i
    cases i <;> simp [coeff_one]
  | succ n ih =>
    intro i
    have h := shift _ _ ih
    have hh := shift _ _ h i
    rw [pow_succ, mul_add, mul_add, pow_two X, ← mul_assoc, coeff_add, coeff_add,
      coeff_mul_C, pow_succ]
    push_cast
    refine le_trans (mul_le_mul_of_nonneg_right
      ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) (by positivity)) ?_
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 12), add_mul, add_mul]
    rw [← pow_two (X : ℤ[X])]
    linarith [h i, ih i]

end OMA.AuxStep

theorem OMA.solution : OMA.R_arxiv_2603_29973_R1_H1_R1.H1 := by
  intro k
  unfold OMA.S_arxiv_2603_29973.trinomial
  rw [map_one, one_mul]
  apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < 3 ^ k)
  rw [← mul_pow, show (8 : ℝ) * 3 = 24 by norm_num]
  exact OMA.AuxStep.bound k k
