import OMAStatements.S_mo_349436
import Mathlib

-- Problem: mo-349436
-- Upstream: https://mathoverflow.net/questions/349436
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_349436

theorem OMA.solution : type_of% @OMA.S_mo_349436.main := by
  constructor
  · intro n P Q s c hP hQ hs
    have inv : ∀ q : ℝ, q ≠ 0 → Rmat P Q s c q * Smat P Q s c q = 1 := by
      intro q hq
      unfold Rmat Smat
      rw [← mul_assoc, ← mul_assoc, mul_assoc (P * _) Q P, hQ, mul_one,
        mul_assoc P, Matrix.diagonal_mul_diagonal]
      have hd : (fun i => s i * q ^ c i * (s i * q ^ (-c i))) = fun _ => (1 : ℝ) := by
        funext i
        rw [mul_mul_mul_comm, ← zpow_add₀ hq, add_neg_cancel, zpow_zero]
        rcases hs i with h | h <;> simp [h]
      rw [hd, Matrix.diagonal_one, mul_one, hP]
    have first (i j : Fin n) :
        Filter.Tendsto
          (fun ε : ℝ => ((Rmat P Q s c (1 + ε) - Smat P Q s c (1 + ε)) i j) / ε)
          (nhdsWithin 0 {0}ᶜ) (nhds (Amat P Q s c i j)) := by
      unfold Rmat Smat Amat
      have entry (v : Fin n → ℝ) : (P * Matrix.diagonal v * Q) i j =
          ∑ k, P i k * v k * Q k j := by
        rw [Matrix.mul_apply]
        simp only [Matrix.mul_diagonal]
      simp only [Matrix.sub_apply, entry,
        ← Finset.sum_sub_distrib, Finset.sum_div]
      apply tendsto_finsetSum
      intro k _
      have d := ((hasDerivAt_zpow (c k) (1 : ℝ) (Or.inl one_ne_zero)).sub
        (hasDerivAt_zpow (-c k) (1 : ℝ) (Or.inl one_ne_zero))).tendsto_slope_zero
      simp only [Pi.sub_apply, one_zpow, mul_one, smul_eq_mul, Int.cast_neg] at d
      have t := (tendsto_const_nhds (x := P i k * s k * Q k j)).mul d
      convert t using 2 <;> ring
    refine ⟨inv, ?_, first, ?_⟩
    · simpa [Rmat, Smat] using inv 1 one_ne_zero
    · intro p q
      apply ((first p.1 q.1).mul (first p.2 q.2)).congr'
      filter_upwards with ε
      simp only [Matrix.add_apply, Matrix.sub_apply, kronecker, div_mul_div_comm, sq]
      ring
  · norm_num
