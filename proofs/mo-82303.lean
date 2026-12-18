import OMAStatements.S_mo_82303
import Mathlib

-- Problem: mo-82303
-- Upstream: https://mathoverflow.net/questions/82303
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_82303 Matrix in
theorem OMA.aux_cs (X : Mat) (w : Vec) (j : Fin 4) :
    columnSum (X * diagonal w) j = ‖w j‖ * columnSum X j := by
  simp [columnSum, mul_diagonal, Finset.mul_sum, mul_comm]

open OMA.S_mo_82303 Matrix in
theorem OMA.aux_cond (B : Mat) (hB : ∀ j, columnSum B j = 1) (hd : B.det ≠ 0)
    (w : Vec) (hw : ∀ j, w j ≠ 0) : condition B ≤ condition (B * diagonal w) := by
  have h1 : normOne B = 1 := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ (fun j _ => (hB j).le)
    · rw [← hB 0]; exact Finset.le_sup' _ (Finset.mem_univ _)
  set M := normOne (B * diagonal w) with hM
  have hMj : ∀ j, ‖w j‖ ≤ M := fun j => by
    have := Finset.le_sup' (columnSum (B * diagonal w)) (Finset.mem_univ j)
    rw [OMA.aux_cs, hB, mul_one] at this; exact this
  have hinv : (B * diagonal w)⁻¹ = diagonal (fun i => (w i)⁻¹) * B⁻¹ := by
    apply Matrix.inv_eq_left_inv
    have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr hd
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc B⁻¹, Matrix.nonsing_inv_mul B hu, Matrix.one_mul,
      diagonal_mul_diagonal]
    rw [← diagonal_one]; congr 1; funext i; exact inv_mul_cancel₀ (hw i)
  unfold condition
  rw [h1, one_mul]
  apply Finset.sup'_le
  intro j _
  have hcj : columnSum B⁻¹ j ≤ M * columnSum (B * diagonal w)⁻¹ j := by
    rw [hinv]
    simp only [columnSum, diagonal_mul, norm_mul, norm_inv, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hp : 0 < ‖w i‖ := norm_pos_iff.mpr (hw i)
    calc ‖B⁻¹ i j‖ = ‖w i‖ * (‖w i‖⁻¹ * ‖B⁻¹ i j‖) := by field_simp
      _ ≤ M * (‖w i‖⁻¹ * ‖B⁻¹ i j‖) :=
        mul_le_mul_of_nonneg_right (hMj i) (by positivity)
  refine hcj.trans ?_
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hMj 0)
  exact mul_le_mul_of_nonneg_left (Finset.le_sup' _ (Finset.mem_univ j)) hM0

open OMA.S_mo_82303 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_82303.main := by
  intro T Jx Jy Hx Hy v A B d
  have hA : A.det = T.det * ∏ j, v j := by simp [A, det_mul, det_diagonal]
  have hiff : A.det = 0 ↔ T.det = 0 ∨ ∃ j, v j = 0 := by
    rw [hA, mul_eq_zero, Finset.prod_eq_zero_iff]; simp
  refine ⟨hiff, ?_, ?_⟩
  · intro h u; rw [det_mul, h, zero_mul]
  intro hne
  have hT : T.det ≠ 0 := fun h => hne (hiff.mpr (Or.inl h))
  have hv : ∀ j, v j ≠ 0 := fun j h => hne (hiff.mpr (Or.inr ⟨j, h⟩))
  have hc : ∀ j, columnSum T j ≠ 0 := by
    intro j h
    apply hT
    apply Matrix.det_eq_zero_of_column_eq_zero j
    intro i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => norm_nonneg (T i j))).mp h i
      (Finset.mem_univ _)
    exact norm_eq_zero.mp this
  have hcC : ∀ j, (columnSum T j : ℂ) ≠ 0 := fun j => by exact_mod_cast hc j
  have hd : ∀ j, d j ≠ 0 := fun j => mul_ne_zero (hcC j) (hv j)
  have hBA : B * diagonal d = A := by
    simp only [B, A, balanced, Matrix.mul_assoc, diagonal_mul_diagonal, d, factors]
    congr 2; funext j; field_simp [hcC j]
  have hAB : A * diagonal (fun j => (d j)⁻¹) = B := by
    rw [← hBA, Matrix.mul_assoc, diagonal_mul_diagonal]
    have : (fun j => d j * (d j)⁻¹) = fun _ => (1 : ℂ) := by
      funext j; exact mul_inv_cancel₀ (hd j)
    rw [this, diagonal_one, Matrix.mul_one]
  have hBcs : ∀ j, columnSum B j = 1 := by
    intro j
    simp only [B, balanced, OMA.aux_cs, norm_inv, Complex.norm_real, Real.norm_eq_abs]
    have : 0 ≤ columnSum T j := Finset.sum_nonneg (fun i _ => norm_nonneg _)
    rw [abs_of_nonneg this]; exact inv_mul_cancel₀ (hc j)
  have hBd : B.det ≠ 0 := by
    intro h; apply hne; rw [← hBA, det_mul, h, zero_mul]
  refine ⟨hd, hBcs, hBd, ?_, ?_, ?_⟩
  · intro a b; rw [mulVec_mulVec, hBA]
  · intro z b; rw [mulVec_mulVec, hAB]
  · intro u hu
    rw [← hBA, Matrix.mul_assoc, diagonal_mul_diagonal]
    exact OMA.aux_cond B hBcs hBd _ (fun j => mul_ne_zero (hd j) (hu j))
