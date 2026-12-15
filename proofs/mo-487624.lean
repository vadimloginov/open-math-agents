import OMAStatements.S_mo_487624
import Mathlib

-- Problem: mo-487624
-- Upstream: https://mathoverflow.net/questions/487624
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_487624
open OMA.S_mo_487624

lemma step (k : ℕ) (hk : 3 ≤ k) :
    blowupChartX (polyAk k) 2 = polyAk (k - 2) := by
  funext a b
  unfold blowupChartX polyAk
  split_ifs <;> first | rfl | omega

lemma resolved (k : ℕ) (hk : 1 ≤ k) :
    ¬ IsSingularAtOrigin (iterBlowupX2 ((k + 1) / 2) (polyAk k)) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : 3 ≤ k
    · rw [show (k + 1) / 2 = (k - 2 + 1) / 2 + 1 by omega, iterBlowupX2, step k h]
      exact ih (k - 2) (by omega) (by omega)
    · have cases : k = 1 ∨ k = 2 := by omega
      rcases cases with rfl | rfl <;>
        norm_num [IsSingularAtOrigin, iterBlowupX2, blowupChartX, polyAk, dx, dy]

end OMA.Aux_mo_487624

open OMA.S_mo_487624 OMA.Aux_mo_487624

theorem OMA.solution : type_of% @OMA.S_mo_487624.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro f
    simp only [IsSingularAtOrigin, dx, dy, Nat.zero_add, Nat.cast_one, one_mul]
    constructor
    · rintro ⟨h0, hx, hy⟩ i j hij
      have cases : (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) := by omega
      rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> assumption
    · exact fun h => ⟨h 0 0 (by decide), h 1 0 (by decide), h 0 1 (by decide)⟩
  · intro k hk
    refine ⟨⟨?_, 0, 2, rfl, by simp [polyAk]⟩, step k, resolved k hk⟩
    intro i j hij
    unfold polyAk
    split_ifs <;> omega
  · let D : Poly2 := fun i j => if (i = 3 ∧ j = 0) ∨ (i = 1 ∧ j = 2) then 1 else 0
    let E : ℕ → ℕ → Poly2 := fun a b i j =>
      if (i = 0 ∧ j = 3) ∨ (i = a ∧ j = b) then 1 else 0
    let X : Poly2 := fun i j => if (i = 4 ∧ j = 0) ∨ (i = 0 ∧ j = 4) then 1 else 0
    refine ⟨D, E 4 0, E 3 1, E 5 0, X, E 6 0,
      ⟨?_, 3, 0, rfl, by simp [D]⟩, ?_,
      ⟨?_, 0, 3, rfl, by simp [E]⟩, ?_,
      ⟨?_, 0, 3, rfl, by simp [E]⟩, ⟨?_, 1, 1, rfl, by norm_num [blowupChartX, E]⟩, ?_,
      ⟨?_, 0, 3, rfl, by simp [E]⟩, ⟨?_, 2, 0, rfl, by norm_num [blowupChartX, E]⟩, ?_,
      ⟨?_, 4, 0, rfl, by simp [X]⟩,
      ⟨?_, 0, 3, rfl, by simp [E]⟩, ⟨?_, 0, 3, rfl, by norm_num [blowupChartX, E]⟩⟩
    all_goals
      first
      | intro i j hij
        dsimp only [blowupChartX, D, E, X]
        split_ifs <;> omega
      | norm_num [IsSingularAtOrigin, dx, dy, blowupChartX, blowupChartY, D, E]
