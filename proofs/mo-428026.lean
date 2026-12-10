import OMAStatements.S_mo_428026
import Mathlib

-- Problem: mo-428026
-- Upstream: https://mathoverflow.net/questions/428026
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_428026

open Polynomial
open scoped BigOperators

private def factorialMoment : ℤ[X] →ₗ[ℤ] ℤ :=
  Polynomial.lsum fun k => LinearMap.toSpanSingleton ℤ ℤ (k.factorial : ℤ)

private theorem factorialMoment_X_pow (k : ℕ) :
    factorialMoment (X ^ k) = k.factorial := by
  rw [X_pow_eq_monomial]
  simp [factorialMoment, Polynomial.sum_monomial_index]

private theorem factorialMoment_shifted_pow (n : ℕ) :
    factorialMoment ((X + C (-1 : ℤ)) ^ n) = OMA.S_mo_428026.derangementCount n := by
  have hc : OMA.S_mo_428026.derangementCount n = numDerangements n := by
    rw [← card_derangements_fin_eq_numDerangements (n := n)]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)
  rw [hc, numDerangements_sum, add_comm X (C (-1 : ℤ)),
    (Commute.all (C (-1 : ℤ)) X).add_pow',
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l => n.choose k • (C (-1 : ℤ) ^ k * X ^ l)), map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hs : k + (n - k) = n := by omega
  rw [Nat.ascFactorial_eq_factorial_mul_choose, hs, Nat.choose_symm hkn,
    map_nsmul, ← map_pow, ← smul_eq_C_mul, map_smul, factorialMoment_X_pow]
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_mul]
  ring

private theorem det_shifted_moments (L : ℤ[X] →ₗ[ℤ] ℤ) (c : ℤ) (n : ℕ) :
    (Matrix.of fun i j : Fin n => L (X ^ (i.val + j.val))).det =
      (Matrix.of fun i j : Fin n => L ((X + C c) ^ (i.val + j.val))).det := by
  let p : Fin n → ℤ[X] := fun i => (X + C c) ^ i.val
  let P : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => (p i).coeff j.val
  let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => L (X ^ i.val * X ^ j.val)
  let B : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => L (p i * p j)
  have hdegree (i : Fin n) : (p i).natDegree = i.val := natDegree_pow_X_add_C _ _
  have hexpand (i : Fin n) : p i = ∑ k : Fin n, P i k • (X : ℤ[X]) ^ k.val := by
    simp only [P, Matrix.of_apply, smul_eq_C_mul]
    rw [Fin.sum_univ_eq_sum_range (fun k => C ((p i).coeff k) * X ^ k)]
    exact (p i).as_sum_range_C_mul_X_pow' (hdegree i ▸ i.isLt)
  have hP : P.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular P]
    · refine Finset.prod_eq_one fun i _ => ?_
      change (p i).coeff i.val = 1
      rw [← hdegree i]
      exact ((monic_X_add_C c).pow i.val).leadingCoeff
    · intro i j hij
      change (p i).coeff j.val = 0
      exact coeff_eq_zero_of_natDegree_lt ((hdegree i).symm ▸ hij)
  have hB : B = P * (A * P.transpose) := by
    ext i j
    change L (p i * p j) = (P * (A * P.transpose)) i j
    rw [hexpand i, hexpand j, Finset.sum_mul]
    simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul,
      smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, A, Matrix.of_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  have hdet : A.det = B.det := by
    rw [hB, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hP, one_mul, mul_one]
  simpa only [A, B, p, ← pow_add] using hdet

theorem factorial_det_eq_derangement_det (n : ℕ) :
    (Matrix.of fun i j : Fin n => (Nat.factorial (i.val + j.val) : ℤ)).det =
      (Matrix.of fun i j : Fin n =>
        (OMA.S_mo_428026.derangementCount (i.val + j.val) : ℤ)).det := by
  simpa only [factorialMoment_X_pow, factorialMoment_shifted_pow] using
    det_shifted_moments factorialMoment (-1) n

end OMA.Aux_mo_428026

theorem OMA.solution : type_of% @OMA.S_mo_428026.main := by
  exact OMA.Aux_mo_428026.factorial_det_eq_derangement_det
