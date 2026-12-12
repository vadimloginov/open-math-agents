import OMAStatements.S_mo_296890
import Mathlib

-- Problem: mo-296890
-- Upstream: https://mathoverflow.net/questions/296890
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_296890
open Matrix
variable {F : Type*} [Field F] [LinearOrder F] [IsOrderedRing F]
variable (A : Matrix (Fin 4) (Fin 4) F) (h : Aᵀ = -A)
include h

lemma equiv (Q : Matrix (Fin 4) (Fin 4) F) :
    let p := fun M : Matrix (Fin 4) (Fin 4) F =>
      M 0 1 * M 2 3 - M 0 2 * M 1 3 + M 0 3 * M 1 2
    p (Qᵀ * A * Q) = Q.det * p A := by
  intro p
  let B := fun x y : Fin 4 → F => (x ᵥ* A) ⬝ᵥ y
  have skew (x y) : B x y = -B y x := by
    unfold B
    rw [← dotProduct_mulVec, ← vecMul_transpose, h, vecMul_neg, dotProduct_neg,
      dotProduct_comm]
  have diag (x) : B x x = 0 := by linarith [skew x x]
  let P := fun v : Fin 4 → Fin 4 → F =>
    B (v 0) (v 1) * B (v 2) (v 3) - B (v 0) (v 2) * B (v 1) (v 3) +
      B (v 0) (v 3) * B (v 1) (v 2)
  have alt (v : Fin 4 → Fin 4 → F) (i j : Fin 4) (e : v i = v j) (lt : i < j) :
      P v = 0 := by
    fin_cases i <;> fin_cases j <;> first | exact absurd lt (by decide) | skip
    · change v 0 = v 1 at e
      simp only [P, e, diag]
      ring
    · change v 0 = v 2 at e
      simp only [P, e, diag]
      rw [skew (v 2) (v 1)]
      ring
    · change v 0 = v 3 at e
      simp only [P, e, diag]
      rw [skew (v 3) (v 1), skew (v 3) (v 2)]
      ring
    · change v 1 = v 2 at e
      simp only [P, e, diag]
      ring
    · change v 1 = v 3 at e
      simp only [P, e, diag]
      rw [skew (v 3) (v 2)]
      ring
    · change v 2 = v 3 at e
      simp only [P, e, diag]
      ring
  let f : AlternatingMap F (Fin 4 → F) F (Fin 4) :=
    ⟨⟨P, by
        intro inst v i x y
        fin_cases i <;> norm_num [P, Function.update_apply, Fin.ext_iff, B, add_vecMul,
          add_dotProduct, dotProduct_add] <;> ring,
      by
        intro inst v i c x
        fin_cases i <;> norm_num [P, Function.update_apply, Fin.ext_iff, B, smul_vecMul,
          smul_dotProduct, dotProduct_smul, smul_eq_mul] <;> ring⟩,
      by
        intro v i j e ne
        rcases lt_or_gt_of_ne ne with l | l
        · exact alt v i j e l
        · exact alt v j i e.symm l⟩
  have base : f (Pi.basisFun F (Fin 4)) = p A := by
    change P _ = _
    simp [P, B, Pi.basisFun_apply, dotProduct_single, p, Matrix.row]
  change f Qᵀ = _
  rw [AlternatingMap.eq_smul_basis_det (Pi.basisFun F (Fin 4)) f]
  change f (Pi.basisFun F (Fin 4)) * (Pi.basisFun F (Fin 4)).det Qᵀ = _
  rw [base, mul_comm Q.det]
  apply congrArg (p A * ·)
  exact (Pi.basisFun_det_apply (R := F) (ι := Fin 4) Qᵀ).trans (det_transpose Q)

lemma square :
    A.det = (A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2)^2 := by
  have swap (i j : Fin 4) : A j i = -A i j := congrArg (fun M => M i j) h
  have diag (i) : A i i = 0 := by linarith [swap i i]
  rw [det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero, det_fin_three, submatrix_apply]
  have s2 : (2 : Fin 3).succ = 3 := rfl
  have c2 : (2 : Fin 3).castSucc = 2 := rfl
  norm_num [Fin.succAbove, s2, c2, Fin.lt_def, Fin.le_def, diag]
  simp only [swap 0 1, swap 0 2, swap 0 3, swap 1 2, swap 1 3, swap 2 3]
  ring

end OMA.Aux_mo_296890

theorem OMA.solution : type_of% @OMA.S_mo_296890.main := by
  intro F _ _ _
  refine ⟨fun A h => ⟨OMA.Aux_mo_296890.square A h, OMA.Aux_mo_296890.equiv A h⟩,
    ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro a b r s ha hb R T g
    have hg : g = a + b - 2 * r + s^2 / 6 := by unfold g R T; ring
    refine ⟨hg, ?_⟩
    intro hr
    rw [hg, hr, mul_zero, sub_zero]
    have hs := sq_nonneg s
    refine ⟨by positivity, ⟨?_, ?_⟩, abs_le.mpr ⟨by linarith, by linarith⟩, ⟨?_, ?_⟩⟩
    · intro e
      exact ⟨by linarith, by linarith, sq_eq_zero_iff.mp (by linarith)⟩
    · rintro ⟨rfl, rfl, rfl⟩
      simp
    · intro e
      rcases le_total b a with h | h
      · rw [abs_of_nonneg (sub_nonneg.mpr h)] at e
        exact ⟨sq_eq_zero_iff.mp (by linarith), Or.inr (by linarith)⟩
      · rw [abs_of_nonpos (sub_nonpos.mpr h)] at e
        exact ⟨sq_eq_zero_iff.mp (by linarith), Or.inl (by linarith)⟩
    · rintro ⟨rfl, rfl | rfl⟩ <;> simp [abs_of_nonneg ha, abs_of_nonneg hb]
  · exact ⟨0, 0, 3, 6, le_rfl, le_rfl, by norm_num, by norm_num, by norm_num⟩
  · intro c hc
    exact ⟨c, 2, 1, 0, hc.le, by norm_num, by norm_num, by ring⟩
  · intro n k a b
    have inner (i : Fin n) : (∑ j, (k i - k j)^2) =
        n * (k i)^2 - 2 * k i * a + ∑ j, (k j)^2 := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, a]
    have eq : 2 * (((n : F) - 1) * a^2 - 2 * n * b) =
        ∑ i, ∑ j, (k i - k j)^2 := by
      simp only [inner, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.sum_mul, ← Finset.mul_sum]
      unfold b a
      ring
    have pos (i : Fin n) : 0 ≤ ∑ j, (k i - k j)^2 :=
      Finset.sum_nonneg fun j _ => sq_nonneg _
    have total := Finset.sum_nonneg (s := Finset.univ) (fun i _ => pos i)
    refine ⟨eq, by linarith, ⟨?_, ?_⟩⟩
    · intro he i j
      rw [he, sub_self, mul_zero] at eq
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => pos i)).mp eq.symm i
        (Finset.mem_univ _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hi j
          (Finset.mem_univ _)))
    · intro he
      have z (i j) : (k i - k j)^2 = 0 := by rw [he i j, sub_self]; simp
      simp only [z, Finset.sum_const_zero] at eq
      linarith
  · intro x y s
    ring
  · exact ⟨4, 2, 2, by norm_num, by norm_num⟩
