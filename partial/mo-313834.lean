import OMAStatements.S_mo_313834
import Mathlib
-- ID: mo-313834
-- UTC: 2026-12-23T00:14:53Z
-- SHA: 20252f7cfaff336b2a9beaebc07772508823432c
-- Main: 8c48b8970be7d1d7dcff56270d6ddd99d7d1b04f
-- Model: GPT-6
-- The full box and the other leading coefficients remain open here.
open OMA.S_mo_313834

theorem OMA.partial_1 (b c : ℤ) : InPrincipalGenus (1,b,c) := by
  obtain ⟨k,r,hr,hb⟩ : ∃ k r : ℤ, (r = 0 ∨ r = 1) ∧ b = 2*k+r :=
    ⟨b/2,b%2,by omega,by omega⟩
  subst b
  have pf : principalForm (formDisc (1,2*k+r,c)) = (1,r,c-k^2-r*k) := by
    rcases hr with h | h <;> subst r
    · have e : formDisc (1,2*k+0,c) = 4*(k^2-c) := by simp [formDisc]; ring
      rw [e]; simp [principalForm]
    · have e : formDisc (1,2*k+1,c) = 4*(k^2+k-c)+1 := by simp [formDisc]; ring
      rw [e]; unfold principalForm
      rw [if_neg (by omega)]
      congr 2 <;> omega
  have aux (R : Type) [CommRing R] :
      FormEquiv R (1,2*k+r,c) (1,r,c-k^2-r*k) := by
    refine ⟨⟨!![1, -(k:R); 0, 1], !![1, (k:R); 0, 1], ?_, ?_⟩, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · intro x y
      simp [formEval]
      ring
  unfold InPrincipalGenus
  rw [pf]
  exact ⟨aux ℝ, fun p _ => aux ℤ_[p]⟩

theorem OMA.partial_2 (X : ℕ) :
    (principalGenusSlice 1 X).card = (2*X+1)^2 := by
  classical
  unfold principalGenusSlice
  rw [Finset.filter_true_of_mem (by intro bc _; exact OMA.partial_1 _ _),
    Finset.card_product, Int.card_Icc, pow_two]
  have e : ((X : ℤ) + 1 - -↑X).toNat = 2*X+1 := by omega
  rw [e]
