import OMAStatements.S_mo_104250
import Mathlib

-- Problem: mo-104250
-- Upstream: https://mathoverflow.net/questions/104250
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_104250.main := by
  intro V _ _ J hJ Jc
  have sq : ∀ w : ℂ ⊗[ℝ] V, Jc (Jc w) = -w := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul z v => simp only [Jc, LinearMap.baseChange_tmul, hJ, TensorProduct.tmul_neg]
    | add x y hx hy => simp only [map_add, hx, hy, neg_add]
  refine ⟨sq, fun w => Jc.map_smul Complex.I w, ?_⟩
  intro w
  rw [map_smul, sq, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
