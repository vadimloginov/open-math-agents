import OMAStatements.S_mo_69591
import Mathlib

-- Problem: mo-69591
-- Upstream: https://mathoverflow.net/questions/69591
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_69591
open Matrix OMA.S_mo_69591

abbrev M := Matrix (Fin 3) (Fin 3) ℝ
abbrev G := specialOrthogonalGroup (Fin 3) ℝ
abbrev U := {A : G // A ∉ branchCut}

lemma detFormula (A : G) : (1 + A.val).det = 2 * (A.val.trace + 1) := by
  obtain ⟨ho, hd⟩ := mem_specialOrthogonalGroup_iff.mp A.property
  have he : A.val * (1 - A.val)ᵀ = -(1 - A.val) := by
    rw [transpose_sub, transpose_one, mul_sub, mul_one,
      (mem_orthogonalGroup_iff _ _).mp ho, neg_sub]
  have hz := congrArg Matrix.det he
  rw [det_mul, hd, det_transpose, det_neg, Fintype.card_fin] at hz
  have hp (B : M) : (1+B).det - (1-B).det = 2 * (B.trace + B.det) := by
    simp [det_fin_three, trace_fin_three]
    ring
  linarith [hp A.val]

noncomputable def f (A : M) := (1-A) * (1+A)⁻¹

lemma eqn {A : M} (h : (1+A).det ≠ 0) : f A * (1+A) = 1-A := by
  rw [f, Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), mul_one]

lemma good {A : M} (h : (1+A).det ≠ 0) : (1+f A).det ≠ 0 := by
  apply det_ne_zero_of_right_inverse (B := (2:ℝ)⁻¹ • (1+A))
  rw [Matrix.mul_smul, add_mul, one_mul, eqn h, add_add_sub_cancel,
    ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

lemma invol {A : M} (h : (1+A).det ≠ 0) : f (f A) = A := by
  have he : (1-f A) * (1+A) = A * ((1+f A) * (1+A)) := by
    rw [sub_mul, add_mul, eqn h]
    noncomm_ring
  have hh := congrArg (fun X : M => X * (1+A)⁻¹) he
  simp only [Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), mul_one] at hh
  rw [f, hh, Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (good h)), mul_one]

lemma sandwich {A X Y : M} (h : (1+A).det ≠ 0)
    (e : (1+A)ᵀ * X * (1+A) = (1+A)ᵀ * Y * (1+A)) : X = Y := by
  have ht : IsUnit (1+A)ᵀ.det := by rw [det_transpose]; exact isUnit_iff_ne_zero.mpr h
  have hh := congrArg (fun Z : M => (1+A)ᵀ⁻¹ * (Z * (1+A)⁻¹)) e
  simp only [Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), mul_one] at hh
  simp only [← Matrix.mul_assoc, nonsing_inv_mul _ ht, one_mul] at hh
  exact hh

lemma skew {A : M} (h : (1+A).det ≠ 0) (ho : Aᵀ * A = 1) : (f A)ᵀ = -f A := by
  apply sandwich h
  rw [← transpose_mul, eqn h, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc,
    eqn h, transpose_sub, transpose_add, transpose_one]
  simp only [add_mul, sub_mul, mul_add, mul_sub, one_mul, mul_one, ho]
  abel

lemma rot {A : M} (h : (1+A).det ≠ 0) (hs : Aᵀ = -A) : f A ∈ G := by
  refine mem_specialOrthogonalGroup_iff.mpr ⟨(mem_orthogonalGroup_iff' _ _).mpr ?_, ?_⟩
  · apply sandwich h
    rw [← Matrix.mul_assoc, ← transpose_mul, eqn h, Matrix.mul_assoc, eqn h,
      mul_one, transpose_sub, transpose_add, transpose_one, hs]
    noncomm_ring
  · have he : 1-A = (1+A)ᵀ := by rw [transpose_add, transpose_one, hs, sub_eq_add_neg]
    rw [f, det_mul, he, det_transpose, det_nonsing_inv, Ring.inverse_eq_inv, mul_inv_cancel₀ h]

abbrev V := Fin 3 → ℝ

def mat (v : V) : M := !![0, v 0, v 1; -v 0, 0, v 2; -v 1, -v 2, 0]
def vec (A : M) : V := ![A 0 1, A 0 2, A 1 2]

lemma ms (v : V) : (mat v)ᵀ = -mat v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat]

lemma mg (v : V) : (1+mat v).det ≠ 0 := by
  simp [det_fin_three, mat]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

lemma mv {A : M} (h : Aᵀ = -A) : mat (vec A) = A := by
  have e (i j : Fin 3) : A j i = -A i j := congrArg (fun B : M => B i j) h
  have d (i : Fin 3) : A i i = 0 := by linarith [e i i]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat, vec, d] <;> exact (e _ _).symm

lemma ug (A : U) : (1+A.val.val).det ≠ 0 := by
  rw [detFormula]
  have hn : A.val.val.trace ≠ -1 := A.property
  exact mul_ne_zero (by norm_num) (by intro h; apply hn; linarith)

lemma cf {X : Type} [TopologicalSpace X] {g : X → M} (hc : Continuous g)
    (hg : ∀ x, (1+g x).det ≠ 0) : Continuous (fun x => f (g x)) := by
  apply Continuous.mul (continuous_const.sub hc)
  apply continuous_iff_continuousAt.mpr
  intro x
  refine ContinuousAt.comp (f := fun y => 1 + g y) (g := Inv.inv) (x := x) (continuousAt_matrix_inv (1+g x) ?_) (continuous_const.add hc).continuousAt
  simp only [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ (hg x)

noncomputable def back (v : V) : U :=
  ⟨⟨f (mat v), rot (mg v) (ms v)⟩, by
    intro he
    have hh := detFormula ⟨f (mat v), rot (mg v) (ms v)⟩
    change (1+f (mat v)).det = 2 * ((f (mat v)).trace + 1) at hh
    change (f (mat v)).trace = -1 at he
    exact good (mg v) (by linarith)⟩

noncomputable def home : U ≃ₜ V where
  toFun A := vec (f A.val.val)
  invFun := back
  left_inv A := by
    apply Subtype.ext
    apply Subtype.ext
    change f (mat (vec (f A.val.val))) = A.val.val
    rw [mv (skew (ug A) ((mem_orthogonalGroup_iff' _ _).mp
      (mem_specialOrthogonalGroup_iff.mp A.val.property).1)), invol (ug A)]
  right_inv v := by
    change vec (f (f (mat v))) = v
    rw [invol (mg v)]
    funext i
    fin_cases i <;> rfl
  continuous_toFun := by
    have hc := cf (continuous_subtype_val.comp continuous_subtype_val) ug
    apply continuous_pi
    intro i
    fin_cases i
    · exact hc.matrix_elem 0 1
    · exact hc.matrix_elem 0 2
    · exact hc.matrix_elem 1 2
  continuous_invFun := by
    have hc : Continuous mat := by
      apply continuous_matrix
      intro i j
      fin_cases i <;> fin_cases j <;> simp [mat] <;> fun_prop
    exact (cf hc mg).subtype_mk _ |>.subtype_mk _

end OMA.Aux_mo_69591
open Matrix OMA.Aux_mo_69591 OMA.S_mo_69591

theorem OMA.solution : type_of% @OMA.S_mo_69591.main := by
  refine ⟨isClosed_eq (continuous_subtype_val.matrix_trace) continuous_const, ?_, ⟨home⟩⟩
  intro A
  change A.val.trace = -1 ↔ _
  have he := Matrix.exists_mulVec_eq_zero_iff (M := A.val+1)
  simp only [add_mulVec, one_mulVec, add_eq_zero_iff_eq_neg] at he
  rw [he, add_comm A.val, detFormula]
  constructor <;> intro h <;> linarith
