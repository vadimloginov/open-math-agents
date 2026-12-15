import OMAStatements.S_mo_456836
import Mathlib

-- Problem: mo-456836
-- Upstream: https://mathoverflow.net/questions/456836
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_456836

theorem OMA.solution : type_of% @OMA.S_mo_456836.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A k x y
    simp only [det2, handleSlide12, linkingNum2]
    constructor <;> ring
  · intro m e x y he
    simp only [det2, blowUp1, linkingNum2]
    refine ⟨by ring, ?_, by ring, ?_⟩
    · linear_combination m * he
    · linear_combination x * y * he
  · intro p a b h
    rcases h with h | h | h | h
    · obtain ⟨t, ht⟩ := Int.dvd_iff_emod_eq_zero.mpr h
      refine ⟨b, Or.inl (Int.dvd_iff_emod_eq_zero.mp ⟨t * b, ?_⟩)⟩
      linear_combination b * ht
    · obtain ⟨t, ht⟩ := Int.dvd_iff_emod_eq_zero.mpr h
      refine ⟨b, Or.inr (Int.dvd_iff_emod_eq_zero.mp ⟨t * b, ?_⟩)⟩
      linear_combination b * ht
    · exact ⟨1, Or.inl (by simpa using h)⟩
    · exact ⟨1, Or.inr (by simpa using h)⟩
  · intro p a b c u
    refine ⟨⟨a, Or.inl (by simp)⟩, ?_, ?_⟩
    · unfold lensHomotopyEquiv
      rw [mul_comm b a]
      exact id
    · intro hu
      have conv (x y : ℤ) : (x - y) % p = 0 ↔ x ≡ y [ZMOD p] :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.symm
      rw [conv] at hu
      have step (r s : ℤ) (hr : a * b ≡ r [ZMOD p]) (hs : b * c ≡ s [ZMOD p]) :
          a * c ≡ r * s * (u * u) [ZMOD p] := by
        calc
          a * c = a * c * (1 * 1) := by ring
          _ ≡ a * c * (b * u * (b * u)) [ZMOD p] := (hu.mul hu).symm.mul_left _
          _ = a * b * (b * c) * (u * u) := by ring
          _ ≡ _ [ZMOD p] := (hr.mul hs).mul_right _
      simp only [lensHomotopyEquiv, ← sub_neg_eq_add, conv]
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      refine ⟨i * j * u, ?_⟩
      rcases hi with hi | hi <;> rcases hj with hj | hj
      · left
        exact (step _ _ hi hj).trans (by ring_nf; exact Int.ModEq.refl _)
      · right
        exact (step _ _ hi hj).trans (by ring_nf; exact Int.ModEq.refl _)
      · right
        exact (step _ _ hi hj).trans (by ring_nf; exact Int.ModEq.refl _)
      · left
        exact (step _ _ hi hj).trans (by ring_nf; exact Int.ModEq.refl _)
  · refine ⟨⟨3, by decide⟩, by unfold lensHomeoEquiv; decide, by decide, ?_⟩
    intro x y
    refine Int.dvd_iff_emod_eq_zero.mp ⟨x * y, ?_⟩
    simp only [chain2, linkingNum2]
    ring
  · refine ⟨by decide, ?_⟩
    rintro ⟨k, hk⟩
    have h : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
    rw [Int.sub_emod, Int.add_emod, Int.mul_emod k k] at hk
    rcases h with h | h | h | h | h <;> norm_num [h] at hk
