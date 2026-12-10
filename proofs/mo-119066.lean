import OMAStatements.S_mo_119066
import Mathlib

-- Problem: mo-119066
-- Upstream: https://mathoverflow.net/questions/119066
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_119066

theorem minor_mul {K : Type} [Field K] {n : ℕ} (M D : Matrix (Fin n) (Fin n) K)
    (i1 i2 j1 j2 : Fin n) :
    (M * D) i1 j1 * (M * D) i2 j2 - (M * D) i1 j2 * (M * D) i2 j1 =
      ∑ m, ∑ m', (M i1 m * M i2 m' - M i1 m' * M i2 m) * (D m j1 * D m' j2) := by
  rw [Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
    Finset.sum_mul_sum, Finset.sum_mul_sum]
  simp only [sub_mul, Finset.sum_sub_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => by ring

theorem third {n : ℕ} (hn : 3 ≤ n) (k j : Fin n) : ∃ i : Fin n, i ≠ k ∧ i ≠ j := by
  have : ∃ t, t < 3 ∧ t ≠ (k : ℕ) ∧ t ≠ (j : ℕ) := by
    by_cases h0 : (k : ℕ) ≠ 0 ∧ (j : ℕ) ≠ 0
    · exact ⟨0, by omega⟩
    by_cases h1 : (k : ℕ) ≠ 1 ∧ (j : ℕ) ≠ 1
    · exact ⟨1, by omega⟩
    exact ⟨2, by omega⟩
  obtain ⟨t, ht, h1, h2⟩ := this
  exact ⟨⟨t, by omega⟩, fun h => h1 (congrArg Fin.val h), fun h => h2 (congrArg Fin.val h)⟩

end OMA.Aux_mo_119066

theorem OMA.solution : type_of% @OMA.S_mo_119066.main := by
  intro K _ n hn A B hA hB h
  classical
  set C := A * B⁻¹ with hCdef
  have hACB : A = C * B := by rw [hCdef, Matrix.nonsing_inv_mul_cancel_right _ _ hB]
  have h1 : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv _ hB
  have hC : ∀ i1 i2 j1 j2 : Fin n, C i1 j1 * C i2 j2 - C i1 j2 * C i2 j1 =
      (1 : Matrix (Fin n) (Fin n) K) i1 j1 * (1 : Matrix (Fin n) (Fin n) K) i2 j2 -
      (1 : Matrix (Fin n) (Fin n) K) i1 j2 * (1 : Matrix (Fin n) (Fin n) K) i2 j1 := by
    intro i1 i2 j1 j2
    have e1 := OMA.Aux_mo_119066.minor_mul A B⁻¹ i1 i2 j1 j2
    have e2 := OMA.Aux_mo_119066.minor_mul B B⁻¹ i1 i2 j1 j2
    rw [h1] at e2
    rw [e1, e2]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => ?_
    rw [h i1 i2 m m']
  have hoff : ∀ k j : Fin n, k ≠ j → C k j = 0 := by
    intro k j hkj
    obtain ⟨i, hik, hij⟩ := OMA.Aux_mo_119066.third hn k j
    have e1 := hC i k i j
    have e2 := hC i k k j
    have e3 := hC i k i k
    simp only [Matrix.one_apply, if_neg hik, if_neg hij, if_neg hkj, if_neg (Ne.symm hik),
      if_true, mul_zero, sub_zero, mul_one] at e1 e2 e3
    linear_combination C k k * e1 - C k i * e2 - C k j * e3
  have hprod : ∀ k l : Fin n, k ≠ l → C k k * C l l = 1 := by
    intro k l hkl
    have e3 := hC k l k l
    simp only [Matrix.one_apply, if_neg hkl, if_neg (Ne.symm hkl),
      if_true, mul_zero, zero_mul, sub_zero, mul_one, hoff k l hkl] at e3
    exact e3
  have hdiag : ∀ k l : Fin n, C k k = C l l := by
    intro k l
    by_cases hkl : k = l
    · rw [hkl]
    obtain ⟨i, hik, hil⟩ := OMA.Aux_mo_119066.third hn k l
    have a1 := hprod i k hik
    have a2 := hprod i l hil
    linear_combination (-C k k) * a2 + C l l * a1
  set i0 : Fin n := ⟨0, by omega⟩ with hi0
  set i1 : Fin n := ⟨1, by omega⟩ with hi1
  have hsq : C i0 i0 * C i0 i0 = 1 := by
    have := hprod i0 i1 (by simp [hi0, hi1, Fin.ext_iff])
    rwa [hdiag i1 i0] at this
  have hCc : C = C i0 i0 • (1 : Matrix (Fin n) (Fin n) K) := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp [hdiag a i0]
    · simp [hab, hoff a b hab]
  rw [hACB, hCc]
  rcases mul_self_eq_one_iff.mp hsq with hc | hc
  · left; rw [hc]; simp
  · right; rw [hc]; simp
