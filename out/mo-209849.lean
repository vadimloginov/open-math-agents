import OMAStatements.S_mo_209849
import Mathlib
-- ID: mo-209849
-- UTC: 2026-12-22T15:55:38Z
-- SHA: 9987deb234f1282684a3c26fe9b42a16f95c0027
-- Model: unknown

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_209849.main := by
  intro t ht
  let a := 2 * (t + 1)
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (a ^ 2)
  have hn' : 0 < (n : ℝ) := lt_trans (sq_pos_of_pos ha) hn
  have : NeZero n := ⟨(Nat.cast_pos.mp hn').ne'⟩
  let μ := (PMF.uniformOfFintype (Bool × Fin n)).toMeasure
  let X : Fin n → Bool × Fin n → ℝ :=
    fun i w => if w.1 = true then (if w.2 = i then a else 0) else 0
  refine ⟨n, inferInstance, Bool × Fin n, inferInstance, μ, inferInstance, X, ?_, ?_⟩
  · intro i
    have hm := measurable_of_countable (X i)
    refine ⟨hm, (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
      Integrable.of_finite, (variance_le_expectation_sq hm.aestronglyMeasurable).trans ?_⟩
    change (∫ w, (X i w) ^ 2 ∂μ) ≤ 1
    unfold μ
    rw [PMF.integral_eq_sum, Fintype.sum_prod_type]
    simp [X, PMF.uniformOfFintype_apply, smul_eq_mul, ite_pow]
    field_simp
    linarith
  · let M := fun w : Bool × Fin n => if w.1 = true then a else 0
    have he : (fun w => Finset.univ.sup' Finset.univ_nonempty (fun i => X i w)) = M := by
      funext w
      apply le_antisymm
      · apply Finset.sup'_le
        intro i _
        unfold X M
        split_ifs <;> linarith
      · exact le_trans (by simp [M, X] : M w ≤ X w.2 w)
          (Finset.le_sup' (fun i => X i w) (Finset.mem_univ w.2))
    have hav : (∫ w, M w ∂μ) = t + 1 := by
      unfold μ
      rw [PMF.integral_eq_sum, Fintype.sum_prod_type]
      simp [M, PMF.uniformOfFintype_apply, smul_eq_mul]
      unfold a
      field_simp
    dsimp only
    rw [he, hav]
    have hp (w : Bool × Fin n) : Finset.univ.sup' Finset.univ_nonempty (fun i => X i w) = M w := congrFun he w
    simp only [hp]
    have hall : {w | t < |M w - (t + 1)|} = Set.univ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      unfold M a
      split
      · exact lt_of_lt_of_le (by linarith) (le_abs_self _)
      · exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
    rw [hall, measure_univ]
