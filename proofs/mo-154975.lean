import OMAStatements.S_mo_154975
import Mathlib

-- Problem: mo-154975
-- Upstream: https://mathoverflow.net/questions/154975
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_154975

open OMA.S_mo_154975 Matrix

noncomputable def mat (q : Quaternion ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩; ⟨-q.imJ, q.imK⟩, ⟨q.re, -q.imI⟩]

theorem det_mat (q : Quaternion ℝ) : (mat q).det = (q.normSq : ℂ) := by
  apply Complex.ext <;> simp [det_fin_two, mat, Quaternion.normSq_def', sq] <;> ring

theorem adj_mat (q : Quaternion ℝ) : (mat q)ᴴ = adjugate (mat q) := by
  rw [adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [mat]

theorem mat_mul (p q : Quaternion ℝ) : mat (p * q) = mat p * mat q := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [mat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

noncomputable def readRow (A : Matrix (Fin 2) (Fin 2) ℂ) : Quaternion ℝ :=
  ⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩

theorem recover (A : Matrix (Fin 2) (Fin 2) ℂ) (d : A.det = 1)
    (u : Aᴴ * A = 1) : mat (readRow A) = A := by
  have h : Aᴴ = adjugate A := by
    calc
      Aᴴ = Aᴴ * (A * adjugate A) := by rw [mul_adjugate, d, one_smul, Matrix.mul_one]
      _ = adjugate A := by rw [← Matrix.mul_assoc, u, Matrix.one_mul]
  rw [adjugate_fin_two] at h
  have x := congrArg (fun M => M 0 0) h
  have y := congrArg (fun M => M 1 0) h
  simp at x y
  apply_fun Neg.neg at y
  rw [neg_neg] at y
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [mat, readRow, ← x, ← y]

noncomputable def forward (q : UnitQuaternions) : SU2 := by
  have h : q.val.normSq = 1 := q.property
  have d : (mat q.val).det = 1 := by rw [det_mat, h, Complex.ofReal_one]
  refine ⟨⟨mat q.val, d⟩, ?_⟩
  change (mat q.val)ᴴ * mat q.val = 1
  rw [adj_mat, adjugate_mul, d, one_smul]

noncomputable def backward (A : SU2) : UnitQuaternions := by
  refine ⟨readRow A.val.val, ?_⟩
  change (readRow A.val.val).normSq = 1
  apply Complex.ofReal_injective
  rw [← det_mat, recover _ A.val.property A.property, A.val.property, Complex.ofReal_one]

end OMA.Aux_mo_154975

open OMA.Aux_mo_154975 in
theorem OMA.solution : type_of% @OMA.S_mo_154975.main := by
  refine ⟨{ toFun := forward
            invFun := backward
            left_inv := ?_
            right_inv := ?_
            map_mul' := ?_ }⟩
  · intro q
    apply Subtype.ext
    rfl
  · intro A
    apply Subtype.ext
    apply Subtype.ext
    exact recover _ A.val.property A.property
  · intro p q
    apply Subtype.ext
    apply Subtype.ext
    exact mat_mul p.val q.val
