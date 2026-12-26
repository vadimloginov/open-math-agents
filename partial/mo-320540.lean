import OMAStatements.S_mo_320540
import Mathlib

-- ID: mo-320540
-- UTC: 2026-12-26T16:33:24Z
-- SHA: 939874372895575c8a52d8f57d082f3c670c2fa3
-- Model: GPT-6
-- The reverse inclusion for regular semisimple elements remains open here.
open NormedSpace OMA.S_mo_320540
open scoped Matrix Matrix.Norms.Operator

set_option maxHeartbeats 1600000 in
theorem OMA.partial_1 {L : Type} [LieRing L] [LieAlgebra ℂ L]
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ L) (x : L) :
    {expAd b y x | y : L} ⊆
    {φ x | (φ : L ≃ₗ⁅ℂ⁆ L) (_ : IsInIdentityComponent b φ)} := by
  rintro _ ⟨y, rfl⟩
  let _ : LieRing (Module.End ℂ L) := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℂ (Module.End ℂ L) := LieAlgebra.ofAssociativeAlgebra
  let T := LinearMap.toMatrixAlgEquiv b
  let a := LieAlgebra.ad ℂ L
  let D := T (a y)
  let E := fun t : ℝ => exp (t • D)
  let N := fun t : ℝ => exp (t • (-D))
  have inv (t : ℝ) : E t * N t = 1 ∧ N t * E t = 1 := by
    unfold E N
    erw [smul_neg, ← exp_add_of_commute (Commute.refl (t • D)).neg_right,
      ← exp_add_of_commute (Commute.refl (t • D)).neg_left]
    simp
  have dE (t : ℝ) : HasDerivAt E (D * E t) t := hasDerivAt_exp_smul_const' D t
  have hlie (u : L) (t : ℝ) : a (T.symm (E t) u) * T.symm (E t) =
      T.symm (E t) * a u := by
    let F : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
      ((T.toLinearMap.comp (a.toLinearMap.comp
        ((LinearMap.applyₗ u).comp T.symm.toLinearMap))).toContinuousLinearMap).restrictScalars ℝ
    have comm (M : Matrix ι ι ℂ) : F (D * M) = D * F M - F M * D := by
      change T (a (T.symm (T (a y) * M) u)) =
        T (a y) * T (a (T.symm M u)) - T (a (T.symm M u)) * T (a y)
      rw [map_mul, T.symm_apply_apply, Module.End.mul_apply]
      change T (a ⁅y, T.symm M u⁆) = _
      rw [a.map_lie, Ring.lie_def, map_sub, map_mul, map_mul]
    let g := fun s => N s * F (E s) * E s
    have dg (s : ℝ) : HasDerivAt g 0 s := by
      have dn : HasDerivAt N (N s * (-D)) s := hasDerivAt_exp_smul_const (-D) s
      have df : HasDerivAt (fun r => F (E r)) (F (D * E s)) s := by
        exact F.hasFDerivAt.comp_hasDerivAt s (dE s)
      rw [comm] at df
      have dz := (dn.mul df).mul (dE s)
      have z : (N s * -D * F (E s) + N s * (D * F (E s) - F (E s) * D)) * E s +
          N s * F (E s) * (D * E s) = 0 := by noncomm_ring
      erw [z] at dz
      exact dz
    have h := is_const_of_deriv_eq_zero (fun s => (dg s).differentiableAt)
      (fun s => (dg s).deriv) t 0
    change N t * F (E t) * E t = N 0 * F (E 0) * E 0 at h
    rw [show N 0 = 1 by simp [N], show E 0 = 1 by simp [E], one_mul, mul_one] at h
    have hh := congrArg (E t * ·) h
    rw [← mul_assoc, ← mul_assoc, (inv t).1, one_mul] at hh
    apply T.injective
    rw [map_mul, map_mul, T.apply_symm_apply]
    change T (a (T.symm (E t) u)) * E t = E t * T (a (T.symm 1 u)) at hh
    rw [map_one, Module.End.one_apply] at hh
    exact hh
  let γ : ℝ → L ≃ₗ⁅ℂ⁆ L := fun t =>
    { toLinearMap := T.symm (E t)
      map_lie' := fun {u v} => congrArg (fun m : Module.End ℂ L => m v) (hlie u t).symm
      invFun := T.symm (N t)
      left_inv := fun u => by
        change (T.symm (N t) * T.symm (E t)) u = u
        rw [← map_mul, (inv t).2, map_one, Module.End.one_apply]
      right_inv := fun u => by
        change (T.symm (E t) * T.symm (N t)) u = u
        rw [← map_mul, (inv t).1, map_one, Module.End.one_apply] }
  refine ⟨γ 1, ⟨γ, ?_, ?_, rfl⟩, ?_⟩
  · change Continuous (fun t => T (T.symm (E t)))
    simp only [AlgEquiv.apply_symm_apply]
    exact continuous_iff_continuousAt.mpr fun t => (dE t).continuousAt
  · ext u
    change T.symm (E 0) u = u
    simp [E]
  · change T.symm (E 1) x = b.equivFun.symm (exp D *ᵥ b.equivFun x)
    apply b.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    have h := LinearMap.toMatrix_mulVec_repr b b (T.symm (E 1)) x
    change T (T.symm (E 1)) *ᵥ b.equivFun x = b.equivFun (T.symm (E 1) x) at h
    rw [T.apply_symm_apply, show E 1 = exp D by simp [E]] at h
    simpa [E] using h.symm

