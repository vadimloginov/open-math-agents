import OMAStatements.S_mo_402192
import Mathlib

-- Problem: mo-402192
-- Upstream: https://mathoverflow.net/questions/402192
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped TensorProduct


theorem OMA.solution : type_of% @OMA.S_mo_402192.main := by
  intro A B C _ _ _
  let F : (TensorProduct ℤ A B →+ C) → (A →+ (B →+ C)) := fun φ =>
    LinearMap.toAddMonoidHom'.comp (TensorProduct.curry φ.toIntLinearMap).toAddMonoidHom
  let G : (A →+ (B →+ C)) → (TensorProduct ℤ A B →+ C) := fun f =>
    TensorProduct.liftAddHom f (fun (r : ℤ) a b => by
      rw [map_zsmul, map_zsmul]
      rfl)
  refine ⟨⟨F, G, ?_, ?_⟩, fun φ a b => rfl⟩
  · intro φ
    apply AddMonoidHom.ext
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  · intro f
    ext a b
    rfl
