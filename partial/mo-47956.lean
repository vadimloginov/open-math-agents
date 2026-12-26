import OMAStatements.S_mo_47956
import Mathlib
-- ID: mo-47956
-- UTC: 2026-12-26T16:00:16Z
-- SHA: 09694040e7ae49fde022bf47ce8d6a3911f040a1
-- Model: GPT-6
-- Arbitrary unary predicates can be read by testing the identity at threshold one.
-- This does not establish NP-hardness or separate an easy norm from NP-hard ones.
open OMA.S_mo_47956

theorem OMA.partial_1 (N : Family) (h : isNorm N) (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) :
    isNorm (fun n A => a n * N n A) ∧ sameIsometries N (fun n A => a n * N n A) := by
  constructor
  · intro n
    obtain ⟨hp, hz, ht, hs⟩ := h n
    refine ⟨fun A => mul_nonneg (ha n).le (hp A), ?_, ?_, ?_⟩
    · intro A
      simp [mul_eq_zero, (ha n).ne', hz]
    · intro A B
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (ht A B) (ha n).le
    · intro c A
      simp only [hs, mul_left_comm]
  · intro n T
    exact ⟨fun e A => congrArg (a n * ·) (e A),
      fun e A => mul_left_cancel₀ (ha n).ne' (e A)⟩

theorem OMA.partial_2 (N : Family) (h : isNorm N) (S : Set ℕ) :
    ∃ M : Family, isNorm M ∧ sameIsometries N M ∧
      ∀ n : ℕ, n ∈ S ↔ 1 ≤ M (n+1) 1 := by
  classical
  let a : ℕ → ℝ
    | 0 => 1
    | n+1 => (if n ∈ S then 1 else 1/2) / N (n+1) 1
  have hp (n : ℕ) : 0 < N (n+1) 1 :=
    lt_of_le_of_ne ((h _).1 _) (Ne.symm (mt ((h _).2.1 1).mp one_ne_zero))
  have ha : ∀ n, 0 < a n := by
    rintro (_|n)
    · exact zero_lt_one
    · exact div_pos (by split <;> norm_num) (hp n)
  obtain ⟨hm, he⟩ := OMA.partial_1 N h a ha
  refine ⟨_, hm, he, ?_⟩
  intro n
  simp only [a, div_mul_cancel₀ _ (hp n).ne']
  by_cases hn : n ∈ S <;> norm_num [hn]
