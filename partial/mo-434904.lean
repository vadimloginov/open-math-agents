import OMAStatements.S_mo_434904
import Mathlib
-- mo-434904
-- UTC: 2026-12-26T00:14:17Z
-- Source: 519fed8f08ba959db0406568530ffd97797681bd
-- Model: GPT-6
-- Covers pointed targets. For general Morita partners tensor products of
-- simples may decompose, and the extremal argument no longer applies.
open CategoryTheory MonoidalCategory OMA.S_mo_434904
theorem OMA.partial_1 (C : Type) [Category.{0} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    (ht : ∀ X Y : C, Simple X → Simple Y → Simple (X ⊗ Y)) :
    HasFrobeniusProperty C := by
  intro d hd n S hs X hx
  obtain ⟨i, _⟩ := hs.2.2 X hx
  have hn : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ _⟩
  have one : ∀ Y : C, Simple Y → d Y = 1 := by
    intro Y hy
    have step (j : Fin n) : ∃ k, d (S k) = d Y * d (S j) := by
      obtain ⟨k, hk⟩ := hs.2.2 _ (ht Y _ hy (hs.1 j))
      exact ⟨k, (hd.1 _ _ hk).symm.trans (hd.2.2.1 _ _)⟩
    apply le_antisymm
    · obtain ⟨j, _, hj⟩ := Finset.exists_max_image _ (fun j => d (S j)) hn
      obtain ⟨k, hk⟩ := step j
      apply le_of_mul_le_mul_right _ (hd.2.2.2 _ (hs.1 j))
      rw [one_mul, ← hk]
      exact hj k (Finset.mem_univ k)
    · obtain ⟨j, _, hj⟩ := Finset.exists_min_image _ (fun j => d (S j)) hn
      obtain ⟨k, hk⟩ := step j
      apply le_of_mul_le_mul_right _ (hd.2.2.2 _ (hs.1 j))
      rw [one_mul, ← hk]
      exact hj k (Finset.mem_univ k)
  rw [one X hx, div_one]
  apply IsIntegral.sum
  intro j _
  rw [one _ (hs.1 j), one_pow]
  exact isIntegral_one

