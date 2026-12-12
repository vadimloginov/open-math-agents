import OMAStatements.S_mo_356284
import Mathlib

-- Problem: mo-356284
-- Upstream: https://mathoverflow.net/questions/356284
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Polynomial Matrix OMA.S_mo_356284

namespace OMA.Aux_mo_356284

lemma rowSum {R : Type} [CommRing R] (P : R[X]) (k N : ℕ)
    (h : k + P.natDegree < N) :
    (∑ j : Fin N, C (if k ≤ j.val then P.coeff (j.val - k) else 0) * X ^ j.val) =
      X ^ k * P := by
  simp_rw [← coeff_X_pow_mul']
  refine (Fin.sum_univ_eq_sum_range (fun i : ℕ => C (Polynomial.coeff (X ^ k * P) i) * X ^ i) N).trans ?_
  exact (as_sum_range_C_mul_X_pow' _ (lt_of_le_of_lt
    (natDegree_mul_le.trans (Nat.add_le_add_right (natDegree_X_pow_le k) _)) h)).symm

lemma bez {R : Type} [CommRing R] (m n : Nat) (h : 0 < m + n) (P Q : R[X])
    (hp : P.natDegree ≤ m) (hq : Q.natDegree ≤ n) :
    ∃ A B : R[X], A * P + B * Q = C (sylvesterResultant m n P Q) := by
  let M := sylvesterMatrix m n P Q
  let z : Fin (m+n) := ⟨0,h⟩
  let a := fun i => C (M.adjugate z i)
  refine ⟨∑ i : Fin (m+n), if i.val < n then a i * X ^ i.val else 0,
    ∑ i : Fin (m+n), if i.val < n then 0 else a i * X ^ (i.val-n), ?_⟩
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  trans ∑ i, a i * ∑ j, C (M i j) * X ^ j.val
  · apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val < n
    · simp only [M, sylvesterMatrix, hi, if_true, zero_mul, add_zero, mul_assoc]
      rw [rowSum P i.val (m+n) (by omega)]
    · simp only [M, sylvesterMatrix, hi, if_false, zero_mul, zero_add, mul_assoc]
      rw [rowSum Q (i.val-n) (m+n) (by omega)]
  · simp_rw [Finset.mul_sum, ← mul_assoc, a, ← map_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← map_sum, ← Matrix.mul_apply, adjugate_mul]
    simp [Matrix.one_apply, z, sylvesterResultant, M, apply_ite C, ite_mul]

end OMA.Aux_mo_356284

theorem OMA.solution : type_of% @OMA.S_mo_356284.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K A _ _ _ d e c v M hc hv
    refine ⟨M.charpoly_monic, ?_⟩
    rw [Matrix.charpoly, AlgHom.map_det]
    let T := (aeval v : K[X] →ₐ[K] A).mapMatrix M.charmatrix
    have ht : e ᵥ* T = 0 := by
      funext j
      change ∑ i, e i * aeval v (M.charmatrix i j) = 0
      simp only [charmatrix_apply, diagonal_apply, apply_ite (aeval v), map_sub,
        aeval_X, map_zero, aeval_C, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [mul_comm, hv, sub_eq_zero]
      exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, mul_comm]
    have he : T.det • e = 0 := by
      have hh := congrArg (fun x => x ᵥ* T.adjugate) ht
      simpa only [vecMul_vecMul, mul_adjugate, vecMul_smul, vecMul_one, zero_vecMul] using hh
    change T.det = 0
    rw [← mul_one T.det, ← hc, Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [mul_smul_comm]
    have hi : T.det * e i = 0 := congrFun he i
    rw [hi, smul_zero]
  · intro R _ m n h P Q hp hq
    obtain ⟨A,B,hb⟩ := OMA.Aux_mo_356284.bez m n h P Q hp hq
    refine ⟨⟨A,B,hb⟩, ?_⟩
    intro S _ φ y py qy
    simpa [eval₂_add, eval₂_mul, py, qy] using congrArg (eval₂ φ y) hb.symm
  · intro D E _ _ ι d a b u hu
    suffices h : ∀ v : E, (clearDenomPoly d a b).eval₂ ι v =
        ι (∏ l, b l) * ∑ j, ι (a j) * u j * v ^ j.val from
      ⟨h, fun v hv => by rw [h, hv, mul_zero]⟩
    intro v
    rw [clearDenomPoly, eval₂_finsetSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X,
      ← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ j), map_mul, map_mul]
    conv_lhs => rw [← one_mul (ι (a j)), ← hu j]
    ring
  · intro D _ _ d a b hb ha
    obtain ⟨k,hk⟩ := ha
    intro h
    have hc := congrArg (fun p : D[X] => p.coeff k.val) h
    simp only [clearDenomPoly, finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, coeff_zero] at hc
    exact mul_ne_zero hk (Finset.prod_ne_zero_iff.mpr fun i _ => hb i) hc
  · intro R _ a b w
    unfold sylvesterResultant
    rw [det_succ_row_zero (n := 3)]
    simp only [Fin.sum_univ_succ, det_fin_three, submatrix_apply]
    norm_num [sylvesterMatrix, Fin.succAbove, Fin.lt_def, Fin.val_succ,
      coeff_add, coeff_sub, coeff_C, coeff_X_pow, coeff_C_mul, coeff_X]
    ring
  · intro R _ a b t w h hw
    subst w
    linear_combination (t ^ 2 + b - a * t) * h
