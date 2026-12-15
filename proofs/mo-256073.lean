import OMAStatements.S_mo_256073
import Mathlib

-- Problem: mo-256073
-- Upstream: https://mathoverflow.net/questions/256073
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_256073
open OMA.S_mo_256073

lemma step (n : ℕ) (d u w : ℕ → ℤ) :
    diagForm (n+1) d u w = diagForm n d u w + d n * u n * w n := by
  simp [diagForm, List.range_succ]

lemma shift (l : ℤ) (u w : ℕ → ℤ) (n : ℕ) :
    diagForm n (shapDiag l) (eAct l u) w =
      diagForm (n+1) (shapDiag l) u (fAct w) ∧
    diagForm n (unitaryDiag l) (eAct l u) w =
      -diagForm (n+1) (unitaryDiag l) u (fAct w) := by
  induction n with
  | zero => simp [fAct, diagForm]
  | succ n ih =>
    constructor
    · rw [step, step (n+1), ih.1, shapDiag, fAct]
      unfold eAct
      ring
    · rw [step, step (n+1), ih.2, unitaryDiag, fAct]
      unfold eAct
      ring

lemma cartan (l : ℤ) (u w d : ℕ → ℤ) (n : ℕ) :
    diagForm n d (hAct l u) w = diagForm n d u (hAct l w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [step, step, ih]
    unfold hAct
    ring

lemma factPos (k : ℕ) : 0 < intFact k := by
  induction k with
  | zero => exact Int.zero_lt_one
  | succ k ih =>
    rw [intFact]
    positivity

lemma compact (k : ℕ) : shapDiag (-1) k = (-1)^k * (intFact k)^2 := by
  induction k with
  | zero => simp [shapDiag, intFact]
  | succ k ih =>
    rw [shapDiag, intFact, ih, pow_succ (-1 : ℤ) k, Nat.cast_succ]
    ring

lemma unitDiag (k : ℕ) : unitaryDiag (-1) k = (intFact k)^2 := by
  induction k with
  | zero => simp [unitaryDiag, intFact]
  | succ k ih =>
    rw [unitaryDiag, intFact, ih, Nat.cast_succ]
    ring

lemma pos (k : ℕ) : 0 < unitaryDiag (-1) k := by
  rw [unitDiag]
  have := factPos k
  positivity

lemma positiveForm (u : ℕ → ℤ) (n : ℕ) :
    0 ≤ diagForm n (unitaryDiag (-1)) u u ∧
    (∀ k, k < n → u k ≠ 0 → 0 < diagForm n (unitaryDiag (-1)) u u) := by
  induction n with
  | zero => simp [diagForm]
  | succ n ih =>
    rw [step, mul_assoc, ← sq]
    have hp := pos n
    have hn := mul_nonneg hp.le (sq_nonneg (u n))
    refine ⟨add_nonneg ih.1 hn, ?_⟩
    intro k hk hu
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl
    · exact add_pos_of_pos_of_nonneg (ih.2 k h hu) hn
    · exact add_pos_of_nonneg_of_pos ih.1 (mul_pos hp (sq_pos_of_ne_zero hu))

end OMA.Aux_mo_256073

open OMA.S_mo_256073 OMA.Aux_mo_256073

theorem OMA.solution : type_of% @OMA.S_mo_256073.main := by
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩, compact, ?_, unitDiag, pos, ?_⟩
  · intro l u k
    cases k <;> simp [casimirAct, hAct, eAct, fAct] <;> ring_nf <;> simp
  · intro l
    omega
  · intro l
    ring
  · intro l
    nlinarith [sq_nonneg (l+1)]
  · intro l
    constructor
    · intro h
      have hs : (l+1)^2 = 0 := by nlinarith
      have := sq_eq_zero_iff.mp hs
      omega
    · rintro rfl
      norm_num
  · intro l n u w _ hw
    refine ⟨?_, ?_, cartan _ _ _ _ _, cartan _ _ _ _ _⟩
    · rw [step, hw n le_rfl, mul_zero, add_zero]
      exact (shift l u w n).1
    · rw [step, hw n le_rfl, mul_zero, add_zero]
      exact (shift l u w n).2
  · intro n k hk
    induction k with
    | zero => exact Int.zero_lt_one
    | succ k ih =>
      rw [shapDiag]
      exact mul_pos (mul_pos (by positivity) (by omega)) (ih (by omega))
  · intro n k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rw [shapDiag]
      by_cases h : n = k
      · simp [h]
      · rw [ih (by omega), mul_zero]
  · intro k
    rw [compact]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (factPos k).ne')
  · rintro n u ⟨k, hk, hu⟩
    exact (positiveForm u n).2 k hk hu
