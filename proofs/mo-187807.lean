import OMAStatements.S_mo_187807
import Mathlib

-- Problem: mo-187807
-- Upstream: https://mathoverflow.net/questions/187807
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_187807
open OMA.S_mo_187807

lemma coord (α : Fin 3 → Bool) (k : Fin 3 → ℤ) (i : Fin 3) :
    shiftedMom α k i ^ 2 ≤ diracEigSq α k :=
  Finset.single_le_sum (f := fun j => shiftedMom α k j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

end OMA.Aux_mo_187807

open OMA.S_mo_187807 OMA.Aux_mo_187807 in
theorem OMA.solution : type_of% @OMA.S_mo_187807.main := by
  have gap : ∀ (α : Fin 3 → Bool) (k : Fin 3 → ℤ),
      (∃ i, α i = false) → (1 / 4 : ℝ) ≤ diracEigSq α k := by
    rintro α k ⟨i, hi⟩
    apply le_trans _ (coord α k i)
    simp only [shiftedMom, hi, Bool.false_eq_true, if_false]
    rcases le_or_gt 0 (k i) with h | h
    · have hp : (0 : ℝ) ≤ k i := by exact_mod_cast h
      nlinarith [sq_nonneg (k i : ℝ)]
    · have hn : k i ≤ -1 := by omega
      have hr : (k i : ℝ) ≤ -1 := by exact_mod_cast hn
      nlinarith [sq_nonneg ((k i : ℝ) + 1)]
  refine ⟨gap, ?_, ?_⟩
  · intro k
    constructor
    · intro h
      funext i
      have hi := coord (fun _ => true) k i
      rw [h] at hi
      have hz := le_antisymm hi (sq_nonneg _)
      simpa [shiftedMom] using hz
    · rintro rfl
      simp [diracEigSq, shiftedMom]
  · intro α
    constructor
    · rintro ⟨k, hk⟩ i
      by_contra hi
      have h := gap α k ⟨i, by simpa using hi⟩
      rw [hk] at h
      norm_num at h
    · intro h
      exact ⟨0, by simp [diracEigSq, shiftedMom, h]⟩
