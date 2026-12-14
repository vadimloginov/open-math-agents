import OMAStatements.S_mo_310397
import Mathlib

-- Problem: mo-310397
-- Upstream: https://mathoverflow.net/questions/310397
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_310397

namespace OMA.Aux_mo_310397

lemma diagTheta {n : ℕ} (a : Fin n → ℂ) (ha : ∀ i, a i ≠ 0) :
    unitaryTheta n (diagGL a ha) =
      diagGL (fun i => (a i.rev)⁻¹) (fun i => inv_ne_zero (ha i.rev)) := by
  change PhiGL n * invTransposeAut n (diagGL a ha) * (PhiGL n)⁻¹ = _
  rw [mul_inv_eq_iff_eq_mul]
  apply Units.ext
  change Phi n * (Matrix.diagonal (fun i => (a i)⁻¹)).transpose =
    Matrix.diagonal (fun i => (a i.rev)⁻¹) * Phi n
  ext i j
  rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Phi, Matrix.of_apply]
  split
  · have e : j = i.rev := by apply Fin.ext; rw [Fin.val_rev]; omega
    rw [e, mul_comm]
  · simp

lemma detDiag {n : ℕ} (a : Fin n → ℂ) (x : ℂ) :
    Matrix.det (1 - x • Matrix.diagonal a) = ∏ i, (1 - x * a i) := by
  rw [← Matrix.diagonal_smul, ← Matrix.diagonal_one, Matrix.diagonal_sub,
    Matrix.det_diagonal]
  rfl

open Polynomial in
lemma factor (d : ℕ) (hd : 0 < d) (y : ℂ) :
    1 - y ^ d = ∏ k : Fin d, (1 - Complex.exp (2 * Real.pi * Complex.I / d) ^ k.val * y) := by
  have h := X_pow_sub_C_eq_prod (Complex.isPrimitiveRoot_exp d hd.ne') hd (rfl : y ^ d = y ^ d)
  have e := congrArg (Polynomial.eval (1 : ℂ)) h
  simp only [eval_sub, eval_pow, eval_X, one_pow, eval_C, eval_prod] at e
  rw [e, ← Fin.prod_univ_eq_prod_range]

end OMA.Aux_mo_310397

open OMA.Aux_mo_310397

theorem OMA.solution : type_of% @OMA.S_mo_310397.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨?_, rfl⟩
    intro p q h
    exact SemidirectProduct.ext (congrArg (fun z : LGroupResGL2 n => z.left.1) h)
      (congrArg (fun z : LGroupResGL2 n => z.right) h)
  · intro n a ha
    exact Prod.ext rfl (diagTheta a ha)
  · intro n g
    constructor
    · rw [pow_two]
      apply SemidirectProduct.ext
      · change (g, unitaryTheta n g) * resGL2LAction n (Multiplicative.ofAdd 1) (g, unitaryTheta n g) = _
        simp only [resGL2LAction, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, if_neg one_ne_zero]
        rfl
      · change Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1
        decide
    · let s := Multiplicative.ofAdd (1 : ZMod 2)
      have hs : s * s = 1 := by unfold s; decide
      have h := map_mul (unitaryLAction n) s s
      rw [hs, map_one] at h
      have ht : unitaryTheta n (unitaryTheta n g) = g :=
        congrArg (fun e : MulAut _ => e g) h.symm
      rw [map_mul, ht, inv_mul_cancel_left]
  · intro n a ha
    rw [diagTheta, Units.val_mul, Matrix.det_mul]
    simp only [diagGL, Matrix.det_diagonal, Finset.prod_inv_distrib]
    have he : (∏ i : Fin n, a i.rev) = ∏ i, a i := Equiv.prod_comp Fin.revPerm a
    rw [he]
    exact mul_inv_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ => ha i)
  · intro n d hd
    refine ⟨?_, fun _ _ => rfl, ?_, ?_⟩
    · intro p q h
      exact Prod.ext (congrArg (fun z : LGroupResGL n d => z.left 0) h)
        (congrArg (fun z : LGroupResGL n d => z.right) h)
    · intro g
      rw [← map_pow, Prod.pow_mk, ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self,
        zero_mul]
      rfl
    · intro x a
      simp only [Matrix.diagonal_pow, detDiag, Pi.pow_apply]
      rw [Finset.prod_comm]
      apply Finset.prod_congr rfl
      intro i _
      simp only [← mul_pow, mul_assoc]
      simpa only [mul_assoc] using factor d hd (x * a i)
