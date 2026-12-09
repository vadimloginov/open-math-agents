import OMAStatements.S_mo_352479
import Mathlib

-- Problem: mo-352479
-- Upstream: https://mathoverflow.net/questions/352479
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_352479.main := by
  classical
  intro C _ _ _ hskel
  refine ⟨fun A B => Finset.sum_congr rfl (fun D _ => mul_comm _ _), ?_⟩
  rintro S v ⟨A1, hA1, hv1⟩
  have key : ∑ A ∈ S, ∑ B ∈ S, v A * v B *
        (∑ D : C, (Fintype.card (D ⟶ A) : ℝ) * (Fintype.card (D ⟶ B) : ℝ)) =
      ∑ D : C, (∑ A ∈ S, v A * (Fintype.card (D ⟶ A) : ℝ)) ^ 2 := by
    symm
    simp_rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun D _ => by ring
  obtain ⟨A0, hA0, hmax⟩ := Finset.exists_max_image (S.filter (fun A => v A ≠ 0))
    (fun A => (Finset.univ.filter (fun B : C => Nonempty (B ⟶ A))).card)
    ⟨A1, by simp [hA1, hv1]⟩
  have hA0' := Finset.mem_filter.mp hA0
  have hw : ∑ A ∈ S, v A * (Fintype.card (A0 ⟶ A) : ℝ) =
      v A0 * (Fintype.card (A0 ⟶ A0) : ℝ) := by
    apply Finset.sum_eq_single A0
    · intro A hA hne
      by_cases hvA : v A = 0
      · simp [hvA]
      · have hempty : IsEmpty (A0 ⟶ A) := by
          by_contra hne'
          rw [not_isEmpty_iff] at hne'
          obtain ⟨f⟩ := hne'
          have h1 := hmax A (Finset.mem_filter.mpr ⟨hA, hvA⟩)
          have hlt : (Finset.univ.filter (fun B : C => Nonempty (B ⟶ A0))).card <
              (Finset.univ.filter (fun B : C => Nonempty (B ⟶ A))).card := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨𝟙 A⟩⟩, ?_⟩
              intro hmem
              obtain ⟨g⟩ := (Finset.mem_filter.mp hmem).2
              exact hne (hskel A A0 ⟨g⟩ ⟨f⟩)
            · intro B hB
              obtain ⟨g⟩ := (Finset.mem_filter.mp hB).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨g ≫ f⟩⟩
          exact absurd hlt (not_lt.mpr h1)
        simp [Fintype.card_eq_zero]
    · intro h
      exact absurd hA0'.1 h
  rw [key]
  have hcard : (0 : ℝ) < (Fintype.card (A0 ⟶ A0) : ℝ) := by
    have : 0 < Fintype.card (A0 ⟶ A0) := Fintype.card_pos_iff.mpr ⟨𝟙 A0⟩
    exact_mod_cast this
  have hpos : 0 < (∑ A ∈ S, v A * (Fintype.card (A0 ⟶ A) : ℝ)) ^ 2 := by
    rw [hw]
    exact sq_pos_of_ne_zero (mul_ne_zero hA0'.2 hcard.ne')
  exact lt_of_lt_of_le hpos
    (Finset.single_le_sum (f := fun D : C => (∑ A ∈ S, v A * (Fintype.card (D ⟶ A) : ℝ)) ^ 2)
      (fun D _ => sq_nonneg _) (Finset.mem_univ A0))
