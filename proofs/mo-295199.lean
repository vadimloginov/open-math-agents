import OMAStatements.S_mo_295199
import Mathlib

-- Problem: mo-295199
-- Upstream: https://mathoverflow.net/questions/295199
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_295199
open OMA.S_mo_295199 Matrix
open scoped ComplexConjugate

def build (z : ℂ × ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![z.1, z.2; -conj z.2, conj z.1]

lemma determinant (z : ℂ × ℂ) :
    (build z).det = ↑(Complex.normSq z.1 + Complex.normSq z.2) := by
  simp [build, det_fin_two, Complex.mul_conj]

def forward (z : S3) : SU 2 := by
  have hd : (build z.val).det = 1 := by
    rw [determinant, show Complex.normSq z.val.1 + Complex.normSq z.val.2 = 1 from z.property,
      Complex.ofReal_one]
  refine ⟨build z.val, mem_unitaryGroup_iff.mpr ?_, hd⟩
  have ha : star (build z.val) = adjugate (build z.val) := by
    rw [adjugate_fin_two]
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [build]
  rw [ha, mul_adjugate, hd, one_smul]

lemma recover (A : SU 2) : build (A.val 0 0, A.val 0 1) = A.val := by
  have ha : star A.val = adjugate A.val := by
    calc
      _ = star A.val * (A.val * adjugate A.val) := by
        rw [mul_adjugate, A.property.2, one_smul, mul_one]
      _ = _ := by rw [← mul_assoc, mem_unitaryGroup_iff'.mp A.property.1, one_mul]
  rw [adjugate_fin_two] at ha
  have h₀ := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) ha
  have h₁ := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) ha
  simp at h₀ h₁
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [build, h₀, h₁]

end OMA.Aux_mo_295199

open OMA.Aux_mo_295199 in
theorem OMA.solution : type_of% @OMA.S_mo_295199.main := by
  constructor
  · constructor
    intro A B
    apply Subtype.ext
    ext i j : 1
    fin_cases i
    fin_cases j
    exact (Matrix.det_fin_one A.val).symm.trans ((A.property.2.trans B.property.2.symm).trans (Matrix.det_fin_one B.val))
  · refine ⟨Equiv.ofBijective forward ⟨?_, ?_⟩⟩
    · intro z w h
      apply Subtype.ext
      exact Prod.ext (congrArg (fun A => A.val 0 0) h) (congrArg (fun A => A.val 0 1) h)
    · intro A
      have hd := determinant (A.val 0 0, A.val 0 1)
      rw [recover A, A.property.2] at hd
      refine ⟨⟨(A.val 0 0, A.val 0 1), ?_⟩, Subtype.ext (recover A)⟩
      exact Complex.ofReal_injective (hd.symm.trans Complex.ofReal_one.symm)
