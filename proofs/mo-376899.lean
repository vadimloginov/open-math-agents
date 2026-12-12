import OMAStatements.S_mo_376899
import Mathlib

-- Problem: mo-376899
-- Upstream: https://mathoverflow.net/questions/376899
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory CategoryTheory.Preadditive OMA.S_mo_376899

namespace OMA.Aux_mo_376899

variable {D : Type} [Category D] (G : Comonad D) (X : D)

lemma faces (n : ℕ) (i j : Fin (n + 1)) (h : i ≤ j) :
    coface G n i X ≫ coface G (n + 1) j.succ X =
      coface G n j X ≫ coface G (n + 1) i.castSucc X := by
  induction n with
  | zero =>
    have hi : i = 0 := Fin.eq_zero _
    have hj : j = 0 := Fin.eq_zero _
    subst i j
    exact G.coassoc X
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact G.coassoc (iterObj G n X)
      | succ j => exact (G.δ.naturality (coface G n j X)).symm
    | succ i =>
      cases j using Fin.cases with
      | zero => exact absurd h (not_le_of_gt (Fin.succ_pos _))
      | succ j =>
        exact (G.map_comp _ _).symm.trans
          ((congrArg G.map (ih i j (Fin.succ_le_succ_iff.mp h))).trans (G.map_comp _ _))

end OMA.Aux_mo_376899

theorem OMA.solution : type_of% @OMA.S_mo_376899.main := by
  constructor
  · intros
    rfl
  intro D _ _ G n X
  refine ⟨OMA.Aux_mo_376899.faces G X n, ?_⟩
  unfold coboundary
  rw [sum_comp]
  simp only [comp_sum, ← Finset.sum_product']
  let P := Fin (n + 1) × Fin (n + 2)
  let S : Finset P := {ij : P | (ij.2 : ℕ) ≤ (ij.1 : ℕ)}
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero,
    ← Finset.sum_neg_distrib]
  let φ : ∀ ij : P, ij ∈ S → P := fun ij hij =>
    (Fin.castLT ij.2 (lt_of_le_of_lt (Finset.mem_filter.mp hij).right (Fin.is_lt ij.1)), ij.1.succ)
  apply Finset.sum_bij φ
  ·
    intro ij hij
    simp_rw [S, φ, Finset.compl_filter, Finset.mem_filter_univ, Fin.val_succ,
      Fin.val_castLT] at hij ⊢
    lia
  ·
    rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' h
    rw [Prod.mk_inj]
    exact ⟨by simpa [φ] using! congr_arg Prod.snd h,
      by simpa [φ, Fin.castSucc_castLT] using! congr_arg Fin.castSucc (congr_arg Prod.fst h)⟩
  ·
    rintro ⟨i', j'⟩ hij'
    simp_rw [S, Finset.compl_filter, Finset.mem_filter_univ, not_le] at hij'
    refine ⟨(j'.pred <| ?_, Fin.castSucc i'), ?_, ?_⟩
    · rintro rfl
      simp only [Fin.val_zero, not_lt_zero] at hij'
    · simpa [S] using! Nat.le_sub_one_of_lt hij'
    · simp only [φ, Fin.castLT_castSucc, Fin.succ_pred]
  ·
    rintro ⟨i, j⟩ hij
    dsimp
    simp only [comp_zsmul, zsmul_comp, smul_smul, ← neg_smul]
    congr 1
    · simp only [φ, Fin.val_succ, Fin.val_castLT, pow_add, pow_one, mul_neg, neg_mul, neg_neg, mul_one]
      apply mul_comm
    · exact (OMA.Aux_mo_376899.faces G X n (φ (i,j) hij).1 i
        (Finset.mem_filter.mp hij).2).symm
