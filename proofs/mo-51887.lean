import OMAStatements.S_mo_51887
import Mathlib

-- Problem: mo-51887
-- Upstream: https://mathoverflow.net/questions/51887
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_51887
open Matrix

lemma nondiag {n : ℕ} (M P Q : Matrix (Fin n) (Fin n) ℂ) (hQP : Q * P = 1) (d : Fin n → ℂ)
    (hM : M = P * diagonal d * Q) (w : Fin n → ℂ) (h2 : M *ᵥ (M *ᵥ w) = 0) : M *ᵥ w = 0 := by
  set u := Q *ᵥ w
  have hMw : M *ᵥ w = P *ᵥ (diagonal d *ᵥ u) := by
    rw [hM, ← mulVec_mulVec, ← mulVec_mulVec]
  have hQPv : ∀ x, Q *ᵥ (P *ᵥ x) = x := by
    intro x; rw [mulVec_mulVec, hQP, one_mulVec]
  have hMM : Q *ᵥ (M *ᵥ (M *ᵥ w)) = diagonal d *ᵥ (diagonal d *ᵥ u) := by
    rw [hMw, hM, ← mulVec_mulVec, ← mulVec_mulVec]
    simp only [hQPv]
  rw [h2, mulVec_zero] at hMM
  have hdu : diagonal d *ᵥ u = 0 := by
    ext i
    have := congrFun hMM i
    simp only [mulVec_diagonal, Pi.zero_apply] at this ⊢
    have h' : (d i * u i) * (d i * u i) = 0 := by linear_combination u i * this.symm
    exact mul_self_eq_zero.mp h'
  rw [hMw, hdu, mulVec_zero]

end OMA.Aux_mo_51887

theorem OMA.solution : type_of% @OMA.S_mo_51887.main := by
  refine ⟨?_, ?_⟩
  · intro A ⟨_, hrow, hcol⟩
    have r0 := hrow 0
    have r1 := hrow 1
    have c0 := hcol 0
    simp only [Fin.sum_univ_two] at r0 r1 c0
    have h01 : A 0 1 = 1 - A 0 0 := by linarith
    have h10 : A 1 0 = 1 - A 0 0 := by linarith
    have h11 : A 1 1 = A 0 0 := by linarith
    refine ⟨⟨!![1, 1; 1, -1], !![1/2, 1/2; 1/2, -1/2], ?_, ?_⟩, ![1, 2 * (A 0 0 : ℂ) - 1], ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    · show A.map (algebraMap ℝ ℂ) = !![1, 1; 1, -1] * Matrix.diagonal ![1, 2 * (A 0 0 : ℂ) - 1] *
        !![1/2, 1/2; 1/2, -1/2]
      have hd : Matrix.diagonal ![1, 2 * (A 0 0 : ℂ) - 1] = !![1, 0; 0, 2 * (A 0 0 : ℂ) - 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> rfl
      rw [hd, Matrix.mul_fin_two, Matrix.mul_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h01, h10, h11] <;> ring
  · intro n hn
    set i0 : Fin n := ⟨0, by omega⟩
    set i1 : Fin n := ⟨1, by omega⟩
    set i2 : Fin n := ⟨2, by omega⟩
    have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
    have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    let u : Fin n → ℝ := fun i => (if i = i0 then 1 else 0) - (if i = i1 then 1 else 0)
    let v : Fin n → ℝ := fun j =>
      (if j = i0 then 1 else 0) + (if j = i1 then 1 else 0) - 2 * (if j = i2 then 1 else 0)
    have hsu : ∑ i, u i = 0 := by
      simp [u, Finset.sum_sub_distrib]
    have hsv : ∑ j, v j = 0 := by
      simp [v, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      norm_num
    have hsvu : ∑ j, v j * u j = 0 := by
      simp [u, v, mul_sub, Finset.sum_sub_distrib, mul_ite, h01, h02, h12, h01.symm]
    have huv : ∀ i j, -2 ≤ u i * v j := by
      intro i j
      simp only [u, v]
      split_ifs <;> norm_num
    let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => 1 / n + 1 / (2 * n) * (u i * v j)
    refine ⟨A, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro i j
      simp only [A, Matrix.of_apply]
      have := huv i j
      have e : 1 / (n : ℝ) + 1 / (2 * n) * (u i * v j) = (2 + u i * v j) / (2 * n) := by
        field_simp
      rw [e]; apply div_nonneg <;> linarith
    · intro i
      simp only [A, Matrix.of_apply, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, hsv]
      field_simp
      ring
    · intro j
      simp only [A, Matrix.of_apply, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.mul_sum]
      simp only [← Finset.sum_mul, hsu]
      field_simp
      ring
    · rintro ⟨P, d, hP⟩
      let w : Fin n → ℂ := fun j => (if j = i0 then 1 else 0) - (if j = i2 then 1 else 0)
      set M := A.map (algebraMap ℝ ℂ)
      have hM : ∀ i j, M i j = ((1 / n + 1 / (2 * n) * (u i * v j) : ℝ) : ℂ) := by
        intro i j; rfl
      have hMw : ∀ i, (Matrix.mulVec M w) i = ((3 / (2 * n) * u i : ℝ) : ℂ) := by
        intro i
        simp only [Matrix.mulVec, dotProduct, hM, w, mul_sub, mul_ite, mul_one, mul_zero,
          Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        simp only [v, h01, h02, h12.symm, h02.symm, if_true, if_false]
        push_cast; ring
      have hMw' : Matrix.mulVec M w = fun i => ((3 / (2 * n) * u i : ℝ) : ℂ) := funext hMw
      have h2 : Matrix.mulVec M (Matrix.mulVec M w) = 0 := by
        ext i
        rw [hMw']
        simp only [Matrix.mulVec, dotProduct, hM, Pi.zero_apply]
        have e : ∀ j, (1 / (n : ℝ) + 1 / (2 * n) * (u i * v j)) * (3 / (2 * n) * u j) =
            3 / (2 * n) * (1 / n) * u j + 3 / (2 * n) * (1 / (2 * n)) * u i * (v j * u j) := by
          intro j; ring
        have hr : ∑ j, (1 / (n : ℝ) + 1 / (2 * n) * (u i * v j)) * (3 / (2 * n) * u j) = 0 := by
          simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hsu, hsvu]; ring
        exact_mod_cast hr
      have := OMA.Aux_mo_51887.nondiag M P.val P.inv P.inv_val d hP w h2
      have h0 := congrFun this i0
      rw [hMw, Pi.zero_apply] at h0
      have hr : (3 / (2 * n) * u i0 : ℝ) = 0 := by exact_mod_cast h0
      have hu0 : u i0 = 1 := by simp [u, h01]
      rw [hu0, mul_one] at hr
      have : (3 / (2 * n) : ℝ) ≠ 0 := by positivity
      exact this hr
