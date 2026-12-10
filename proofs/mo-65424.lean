import OMAStatements.S_mo_65424
import Mathlib

-- Problem: mo-65424
-- Upstream: https://mathoverflow.net/questions/65424
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_65424
open Matrix
open scoped MatrixOrder

lemma prod_ineq {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    1 + ∏ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s ha hs ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have h1 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg (fun i _ => hf i)
    have := hf a
    nlinarith

lemma det_one_add {n : ℕ} (hn : 1 ≤ n) (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosDef) :
    1 + M.det ≤ (1 + M).det := by
  have hH := hM.1
  have hspec := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  rw [hH.det_eq_prod_eigenvalues]
  conv_rhs => rw [hspec, Matrix.mul_assoc, Matrix.det_one_add_mul_comm, Matrix.mul_assoc,
    Unitary.coe_star_mul_self, Matrix.mul_one]
  rw [show (1 : Matrix (Fin n) (Fin n) ℝ) + diagonal (RCLike.ofReal ∘ hH.eigenvalues) =
      diagonal (fun i => 1 + hH.eigenvalues i) by
    rw [← diagonal_one, diagonal_add]; rfl, det_diagonal]
  simpa using prod_ineq Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) hH.eigenvalues (fun i => (hM.eigenvalues_pos i).le)

lemma key {n : ℕ} (hn : 1 ≤ n) (A B : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (hB : B.PosDef) :
    A.det + B.det ≤ (A + B).det := by
  set S := CFC.sqrt A
  have hS0 : 0 ≤ S := CFC.sqrt_nonneg A
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hSH : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp hS0).1
  have hdetS : S.det * S.det = A.det := by rw [← det_mul, hSS]
  have hdetA := hA.det_pos
  have hSdet : S.det ≠ 0 := by intro h; rw [h] at hdetS; linarith
  have hSu : IsUnit S.det := isUnit_iff_ne_zero.mpr hSdet
  set T := S⁻¹ with hTdef
  have hTS : T * S = 1 := Matrix.nonsing_inv_mul S hSu
  have hST : S * T = 1 := Matrix.mul_nonsing_inv S hSu
  have hTH : Tᴴ = T := by rw [hTdef, Matrix.conjTranspose_nonsing_inv, hSH]
  set M := T * B * T with hMdef
  have hM : M.PosDef := by
    have := hB.conjTranspose_mul_mul_same (B := T) (Matrix.mulVec_injective_of_isUnit
      (Matrix.isUnit_nonsing_inv_iff.mpr ((Matrix.isUnit_iff_isUnit_det S).mpr hSu)))
    rwa [hTH] at this
  have hBeq : B = S * M * S := by
    rw [hMdef, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hST, Matrix.one_mul, Matrix.mul_assoc,
      hTS, Matrix.mul_one]
  have hAB : A + B = S * (1 + M) * S := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hSS, ← hBeq]
  have := det_one_add hn M hM
  have hMd := hM.det_pos
  clear_value M T S
  rw [hAB, hBeq, det_mul, det_mul, det_mul, det_mul, ← hdetS]
  have hMd := hM.det_pos
  nlinarith [mul_self_nonneg S.det]

end OMA.Aux_mo_65424

theorem OMA.solution : type_of% @OMA.S_mo_65424.main := by
  intro n hn A B hA hB
  exact OMA.Aux_mo_65424.key hn A B hA hB
