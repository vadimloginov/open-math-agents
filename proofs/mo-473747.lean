import OMAStatements.S_mo_473747
import Mathlib

-- Problem: mo-473747
-- Upstream: https://mathoverflow.net/questions/473747
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_473747.main := by
  intro V _ _ _ Q hQ I _ _ e f a
  have hld : ∀ v, lineDeriv ℝ (⇑f) a v = f v := by
    intro v
    have h := ((LinearMap.toContinuousLinearMap f).hasFDerivAt (x := a)).hasLineDerivAt v
    simpa using h.lineDeriv
  have hdot : ∀ x y : V, OMA.S_mo_473747.dot Q (CliffordAlgebra.ι Q x) (CliffordAlgebra.ι Q y) =
      algebraMap ℝ (CliffordAlgebra Q) (QuadraticMap.associated Q x y) := by
    intro x y
    unfold OMA.S_mo_473747.dot
    rw [CliffordAlgebra.ι_mul_ι_add_swap, Algebra.smul_def, ← map_mul]
    congr 1
  have hsum : OMA.S_mo_473747.doranTrace Q hQ e f a =
      algebraMap ℝ (CliffordAlgebra Q) (Matrix.trace (LinearMap.toMatrix e e f)) := by
    unfold OMA.S_mo_473747.doranTrace OMA.S_mo_473747.divergence OMA.S_mo_473747.reciprocalFrame
    simp_rw [hld, hdot, ← map_sum]
    congr 1
    unfold Matrix.trace
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    calc QuadraticMap.associated Q
          (LinearMap.BilinForm.dualBasis (QuadraticMap.associated Q) hQ e i) (f (e i))
        = QuadraticMap.associated Q
          (LinearMap.BilinForm.dualBasis (QuadraticMap.associated Q) hQ e i)
            (∑ j, e.repr (f (e i)) j • e j) := by rw [e.sum_repr]
      _ = ∑ j, e.repr (f (e i)) j * QuadraticMap.associated Q
          (LinearMap.BilinForm.dualBasis (QuadraticMap.associated Q) hQ e i) (e j) := by
            rw [map_sum]
            simp only [map_smul, smul_eq_mul]
      _ = e.repr (f (e i)) i := by
            simp [LinearMap.BilinForm.apply_dualBasis_left]
  refine ⟨?_, hsum⟩
  rw [hsum, LinearMap.trace_eq_matrix_trace ℝ e]
