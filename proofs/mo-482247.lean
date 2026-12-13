import OMAStatements.S_mo_482247
import Mathlib

-- Problem: mo-482247
-- Upstream: https://mathoverflow.net/questions/482247
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped TensorProduct


theorem OMA.solution : type_of% @OMA.S_mo_482247.main := by
  intro k V _ _ _ _ n hn B hB
  let a := Module.finBasisOfFinrankEq k V hn
  let E : (V [⋀^Fin n]→ₗ[k] k) ≃ₗ[k] k :=
    { toFun := fun w => w a
      invFun := fun x => x • a.det
      left_inv := fun w => (AlternatingMap.eq_smul_basis_det a w).symm
      right_inv := fun x => by simp [Module.Basis.det_self]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let d := (LinearMap.BilinForm.toMatrix a B).det
  have hd : d ≠ 0 := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero a).mp hB
  let D : k ≃ₗ[k] k :=
    { toFun := fun x => x / d
      invFun := fun x => x * d
      left_inv := fun x => div_mul_cancel₀ x hd
      right_inv := fun x => mul_div_cancel_right₀ x hd
      map_add' := fun x y => add_div x y d
      map_smul' := fun x y => by simp [mul_div_assoc] }
  refine ⟨((TensorProduct.congr E E).trans (TensorProduct.lid k k)).trans D, ?_⟩
  intro b u v
  change u a * v a / d = _
  have evalB (w : V [⋀^Fin n]→ₗ[k] k) : w b = w a * a.det b := by
    exact congrArg (fun z : V [⋀^Fin n]→ₗ[k] k => z b)
      (AlternatingMap.eq_smul_basis_det a w)
  rw [evalB u, evalB v, ← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix a b B,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, ← a.det_apply]
  change _ = _ / (a.det b * d * a.det b)
  have ht := (a.isUnit_det b).ne_zero
  field_simp
