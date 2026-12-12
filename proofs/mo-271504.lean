import OMAStatements.S_mo_271504
import Mathlib

-- Problem: mo-271504
-- Upstream: https://mathoverflow.net/questions/271504
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)






namespace OMA.Aux_mo_271504
open OMA.S_mo_271504 Matrix
open scoped Matrix ComplexConjugate

noncomputable def F (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let z : ℂ := ⟨(A 0 0 + A 1 1)/2, (A 1 0 - A 0 1)/2⟩
  let w : ℂ := ⟨(A 0 0 - A 1 1)/2, (A 1 0 + A 0 1)/2⟩
  !![z, w; conj w, conj z]

noncomputable def G (B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(B 0 0).re + (B 0 1).re, (B 0 1).im - (B 0 0).im;
     (B 0 0).im + (B 0 1).im, (B 0 0).re - (B 0 1).re]

lemma detF (A) : (F A).det = (A.det : ℂ) := by
  apply Complex.ext <;> simp [det_fin_two, F] <;> ring

lemma GF (A) : G (F A) = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [G, F] <;> ring

lemma form (A) : (F A)ᴴ * hermForm * F A = (F A).det • hermForm := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [hermForm, mul_apply, Fin.sum_univ_two, det_fin_two, F] <;> ring

lemma prod (A B) : F (A * B) = F A * F B := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [F, mul_apply, Fin.sum_univ_two] <;> ring

lemma FG (B : Matrix (Fin 2) (Fin 2) ℂ) (d : B.det = 1)
    (h : Bᴴ * hermForm * B = hermForm) : F (G B) = B := by
  have e : Bᴴ * hermForm = hermForm * adjugate B := by
    calc
      _ = Bᴴ * hermForm * (B * adjugate B) := by rw [mul_adjugate, d, one_smul, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, h]
  have a := congrArg (fun M => M 0 0) e
  have b := congrArg (fun M => M 1 0) e
  simp [adjugate_fin_two, hermForm, mul_apply, Fin.sum_univ_two] at a b
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [F, G, ← a, ← b] <;>
    apply Complex.ext <;> simp <;> ring

noncomputable def forward (A : SpecialLinearGroup (Fin 2) ℝ) : SU11 :=
  have d : (F A.1).det = 1 := by rw [detF, A.2, Complex.ofReal_one]
  ⟨⟨F A.1, d⟩, show (F A.1)ᴴ * hermForm * F A.1 = hermForm by
    rw [form, d, one_smul]⟩

end OMA.Aux_mo_271504

open OMA.Aux_mo_271504 in
theorem OMA.solution : type_of% @OMA.S_mo_271504.main := by
  refine ⟨MulEquiv.ofBijective (show Matrix.SpecialLinearGroup (Fin 2) ℝ →*
      OMA.S_mo_271504.SU11 from
    { toFun := forward
      map_one' := by
        apply Subtype.ext
        apply Subtype.ext
        change F 1 = 1
        ext i j
        fin_cases i <;> fin_cases j <;> apply Complex.ext <;> norm_num [F, Matrix.one_apply]
      map_mul' := fun A B => Subtype.ext (Subtype.ext (prod A.1 B.1)) }) ?_⟩
  constructor
  · intro A B h
    have e : F A.1 = F B.1 := congrArg (fun X : OMA.S_mo_271504.SU11 => X.1.1) h
    exact Subtype.ext ((GF A.1).symm.trans ((congrArg G e).trans (GF B.1)))
  · intro B
    have e := FG B.1.1 B.1.2 B.2
    have d : (G B.1.1).det = 1 := by
      apply Complex.ofReal_injective
      rw [← detF, e, B.1.2, Complex.ofReal_one]
    exact ⟨⟨G B.1.1, d⟩, Subtype.ext (Subtype.ext e)⟩
