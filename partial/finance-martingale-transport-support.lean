import OMAStatements.S_finance_martingale_transport_support
-- ID: finance-martingale-transport-support
-- UTC: 2026-12-24T11:08:00Z
-- SHA: 9a1bda6c952de8cb666a7fe9e1e7f8506be4c722
-- Model: GPT-6
-- Covers invertible mixtures of coordinate squares. General mixed terms remain open.
open MvPolynomial OMA.S_finance_martingale_transport_support

theorem OMA.partial_1 {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (ha : A.det ≠ 0) :
    let q : Fin d → MvPolynomial (Fin d) ℝ := fun i => ∑ j, C (A i j) * X j ^ 2
    ∃ P : Fin d → MvPolynomial (Fin d) ℝ, (∀ i, (P i).totalDegree ≤ 1) ∧
        (solutions fun i => q i + P i).encard = 2 ^ d ∧
          ∀ y ∈ solutions (fun i => q i + P i), IsNondegenerate (fun i => q i + P i) y := by
  intro q
  let P : Fin d → MvPolynomial (Fin d) ℝ := fun i => C (-∑ j, A i j)
  let F := fun i => q i + P i
  have he (y : Fin d → ℝ) : y ∈ solutions F ↔ ∀ i, y i ^ 2 = 1 := by
    have hi : Function.Injective A.mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr (A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr ha))
    have h : y ∈ solutions F ↔ A.mulVec (fun i => y i ^ 2) = A.mulVec (fun _ => 1) := by
      rw [_root_.funext_iff]
      simp [solutions, F, q, P, Matrix.mulVec, dotProduct, ← sub_eq_add_neg, sub_eq_zero]
    rw [h, hi.eq_iff, _root_.funext_iff]
  refine ⟨P, by intro i; unfold P; rw [totalDegree_C]; omega, ?_, ?_⟩
  · let f : (Fin d → Bool) → Fin d → ℝ := fun b i => if b i then 1 else -1
    have hf : Function.Injective f := by
      intro b c h
      funext i
      have e := congrFun h i
      cases hb : b i <;> cases hc : c i <;> first | rfl | norm_num [f, hb, hc] at e
    have hs : solutions F = Set.range f := by
      ext y
      rw [he]
      constructor
      · intro h
        refine ⟨fun i => decide (y i = 1), ?_⟩
        funext i
        rcases sq_eq_one_iff.mp (h i) with e|e <;> norm_num [f, e]
      · rintro ⟨b, rfl⟩ i
        unfold f
        split <;> norm_num
    change (solutions F).encard = _
    rw [hs, ← Set.image_univ, hf.encard_image]
    simp [Set.encard_univ]
  · intro y hy
    replace hy := (he y).mp hy
    have hJ : (Matrix.of fun i j => eval y (pderiv j (F i))) =
        A * Matrix.diagonal (fun j => 2 * y j) := by
      ext i j
      simp [F, q, P, pderiv_X, Matrix.mul_diagonal, Pi.single_apply, mul_ite]
    change (Matrix.of fun i j => eval y (pderiv j (F i))).det ≠ 0
    rw [hJ, Matrix.det_mul, Matrix.det_diagonal]
    apply mul_ne_zero ha
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact mul_ne_zero (by norm_num) (by intro h; simpa [h] using hy i)

#print axioms OMA.partial_1
