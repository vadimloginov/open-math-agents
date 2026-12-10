import OMAStatements.S_mo_396326
import Mathlib

-- Problem: mo-396326
-- Upstream: https://mathoverflow.net/questions/396326
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_396326
open Matrix

lemma sylvester {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) (hP : P.PosDef) (hQ : Q.PosDef) (h : P * X = -(X * Q)) :
    X = 0 := by
  have hH := hQ.1
  have hy : ∀ j, X *ᵥ ⇑(hH.eigenvectorBasis j) = 0 := by
    intro j
    set u := ⇑(hH.eigenvectorBasis j)
    set lam := hH.eigenvalues j
    have hlam : 0 < lam := hQ.eigenvalues_pos j
    have hu : Q *ᵥ u = lam • u := hH.mulVec_eigenvectorBasis j
    set y := X *ᵥ u
    have hPy : P *ᵥ y = (-lam) • y := by
      simp only [y]
      rw [mulVec_mulVec, h, neg_mulVec, ← mulVec_mulVec, hu, mulVec_smul, neg_smul]
    by_contra hy0
    have h1 := hP.dotProduct_mulVec_pos hy0
    rw [hPy, dotProduct_smul, smul_eq_mul] at h1
    have h2 := dotProduct_star_self_nonneg y
    nlinarith
  have hXU : X * (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) = 0 := by
    ext i j
    have := congrFun (hy j) i
    simp only [mulVec, dotProduct] at this
    simp only [mul_apply, Matrix.IsHermitian.eigenvectorUnitary_apply, Matrix.zero_apply]
    exact this
  calc X = X * ((hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
        star (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)) := by
          rw [Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2, Matrix.mul_one]
    _ = 0 := by rw [← Matrix.mul_assoc, hXU, Matrix.zero_mul]

end OMA.Aux_mo_396326

theorem OMA.solution : type_of% @OMA.S_mo_396326.main := by
  intro n m A P Q hP hQ hP2 hQ2
  -- P A = A Q
  have hPA : P * A = A * Q := by
    have h0 : P * (P * A - A * Q) = -((P * A - A * Q) * Q) := by
      have e : P * (P * A) = A * (Q * Q) := by
        rw [← Matrix.mul_assoc, hP2, hQ2, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
          Matrix.mul_one, Matrix.mul_assoc]
      rw [Matrix.mul_sub, Matrix.sub_mul, e, Matrix.mul_assoc, Matrix.mul_assoc]
      noncomm_ring
    have := OMA.Aux_mo_396326.sylvester P Q _ hP hQ h0
    exact sub_eq_zero.mp this
  have hdP := hP.det_pos
  have hdQ := hQ.det_pos
  have huP : IsUnit P.det := isUnit_iff_ne_zero.mpr hdP.ne'
  have huQ : IsUnit Q.det := isUnit_iff_ne_zero.mpr hdQ.ne'
  have hPinvP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P huP
  have hQQinv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q huQ
  have hPiA : P⁻¹ * A = A * Q⁻¹ := by
    calc P⁻¹ * A = P⁻¹ * A * (Q * Q⁻¹) := by rw [hQQinv, Matrix.mul_one]
      _ = P⁻¹ * (P * A) * Q⁻¹ := by rw [hPA]; simp only [Matrix.mul_assoc]
      _ = A * Q⁻¹ := by rw [← Matrix.mul_assoc, hPinvP, Matrix.one_mul]
  have hS : Q - A.transpose * P⁻¹ * A = Q⁻¹ := by
    rw [Matrix.mul_assoc, hPiA, ← Matrix.mul_assoc]
    have : A.transpose * A = Q * Q - 1 := by rw [hQ2]; abel
    rw [this, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hQQinv, Matrix.mul_one]
    abel
  let _ : Invertible P := Matrix.invertibleOfIsUnitDet P huP
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, hS]
  have hdet : P.det = Q.det := by
    have e1 : P.det * P.det = Q.det * Q.det := by
      rw [← Matrix.det_mul, ← Matrix.det_mul, hP2, hQ2, add_comm, Matrix.det_one_add_mul_comm,
        add_comm]
    nlinarith
  rw [hdet, ← Matrix.det_mul, hQQinv, Matrix.det_one]
