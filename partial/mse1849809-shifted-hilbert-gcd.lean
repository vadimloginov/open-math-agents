import OMAStatements.S_mse1849809_shifted_hilbert_gcd
-- ID: mse1849809-shifted-hilbert-gcd
-- UTC: 2026-12-23T21:56:48Z
-- SHA: a2a3827b053b8268101cee45a59acc904dc8c506
-- Model: GPT-6
-- Missing invertibility, integrality, and the sharp gcd formula.
open OMA.S_mse1849809_shifted_hilbert_gcd Finset
theorem OMA.partial_1 (n : ℕ) (k : ℤ) (hk : k ∉ Set.Icc (1 - 2 * (n : ℤ)) (-1))
    (h : IsUnit (A n k).det) :
    (∑ i, ∑ j, (A n k)⁻¹ i j) = (n : ℚ) * (n + k) := by
  let B := (A n k)⁻¹
  have r (i : Fin n) : ∑ j, B i j * A n k j i = 1 := by
    rw [← Matrix.mul_apply, show B * A n k = 1 from Matrix.nonsing_inv_mul _ h, Matrix.one_apply_eq]
  have c (j : Fin n) : ∑ i, B i j * A n k j i = 1 := by
    simp_rw [mul_comm (B _ _)]
    rw [← Matrix.mul_apply, show A n k * B = 1 from Matrix.mul_nonsing_inv _ h, Matrix.one_apply_eq]
  have e (i j : Fin n) : B i j =
      ((k : ℚ) + i.val + 1) * (B i j * A n k j i) + j.val * (B i j * A n k j i) := by
    have d : (k : ℚ) + j.val + i.val + 1 ≠ 0 := by
      exact_mod_cast (show k + (j.val : ℤ) + i.val + 1 ≠ 0 by
        simp only [Set.mem_Icc] at hk
        omega)
    simp only [A, Matrix.of_apply]
    field_simp
    ring
  change (∑ i, ∑ j, B i j) = _
  conv_lhs => enter [2,i,2,j]; rw [e i j]
  simp only [sum_add_distrib, ← mul_sum, r, mul_one]
  rw [sum_comm (f := fun i j : Fin n => (j.val : ℚ) * (B i j * A n k j i))]
  simp only [← mul_sum, c, mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have s : 2 * (∑ i : Fin n, (i.val : ℚ)) = (n : ℚ) * (n - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℚ)) n]
    clear e c r B h hk
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ]; push_cast; linarith
  linarith
