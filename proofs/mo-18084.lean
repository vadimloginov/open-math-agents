import OMAStatements.S_mo_18084
import Mathlib

-- Problem: mo-18084
-- Upstream: https://mathoverflow.net/questions/18084
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_18084

lemma real_ineq (cA cB cC xAB xBC xAC xABC : ℝ)
    (h0 : 0 ≤ xABC) (h1 : xABC ≤ xAB) (h2 : xABC ≤ xBC) (h3 : xABC ≤ xAC)
    (hA : xAB + xAC - xABC ≤ cA) (hB : xAB + xBC - xABC ≤ cB) (hC : xAC + xBC - xABC ≤ cC)
    (pAB : 0 < cA + cB - xAB) (pBC : 0 < cB + cC - xBC) (pAC : 0 < cA + cC - xAC) :
    1 - xAC / (cA + cC - xAC) ≤
      (1 - xAB / (cA + cB - xAB)) + (1 - xBC / (cB + cC - xBC)) := by
  set uAB := cA + cB - xAB
  set uBC := cB + cC - xBC
  set uAC := cA + cC - xAC
  set β := cB - xAB - xBC + xABC
  set N := uAC + β
  have hβ : 0 ≤ β := by simp only [β]; linarith
  have hN : 0 < N := by simp only [N]; linarith
  rw [one_sub_div pAB.ne', one_sub_div pBC.ne', one_sub_div pAC.ne']
  have k1 : (uAC - xAC) / uAC ≤ (uAC - xAC + β) / N := by
    rw [div_le_div_iff₀ pAC hN]; simp only [N]; nlinarith
  have k2 : (uAB - xAB) / N ≤ (uAB - xAB) / uAB :=
    div_le_div_of_nonneg_left (by simp only [uAB]; linarith) pAB
      (by simp only [N, uAC, uAB, β]; linarith)
  have k3 : (uBC - xBC) / N ≤ (uBC - xBC) / uBC :=
    div_le_div_of_nonneg_left (by simp only [uBC]; linarith) pBC
      (by simp only [N, uAC, uBC, β]; linarith)
  have k4 : (uAC - xAC + β) / N ≤ (uAB - xAB) / N + (uBC - xBC) / N := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hN.le
    simp only [uAC, uAB, uBC, β]; linarith
  linarith

end OMA.Aux_mo_18084

theorem OMA.solution : type_of% @OMA.S_mo_18084.main := by
  intro α _ A B C hA hB hC
  have uAB := Finset.card_union_add_card_inter A B
  have uBC := Finset.card_union_add_card_inter B C
  have uAC := Finset.card_union_add_card_inter A C
  have s1 : (A ∩ B ∩ C).card ≤ (A ∩ B).card :=
    Finset.card_le_card (fun x hx => by simp only [Finset.mem_inter] at hx ⊢; tauto)
  have s2 : (A ∩ B ∩ C).card ≤ (B ∩ C).card :=
    Finset.card_le_card (fun x hx => by simp only [Finset.mem_inter] at hx ⊢; tauto)
  have s3 : (A ∩ B ∩ C).card ≤ (A ∩ C).card :=
    Finset.card_le_card (fun x hx => by simp only [Finset.mem_inter] at hx ⊢; tauto)
  have rA : (A ∩ B).card + (A ∩ C).card ≤ A.card + (A ∩ B ∩ C).card := by
    have e := Finset.card_union_add_card_inter (A ∩ B) (A ∩ C)
    have e2 : (A ∩ B) ∩ (A ∩ C) = A ∩ B ∩ C := by
      ext x; simp only [Finset.mem_inter]; tauto
    have e3 : ((A ∩ B) ∪ (A ∩ C)).card ≤ A.card :=
      Finset.card_le_card (fun x hx => by simp only [Finset.mem_union, Finset.mem_inter] at hx; tauto)
    rw [e2] at e; omega
  have rB : (A ∩ B).card + (B ∩ C).card ≤ B.card + (A ∩ B ∩ C).card := by
    have e := Finset.card_union_add_card_inter (A ∩ B) (B ∩ C)
    have e2 : (A ∩ B) ∩ (B ∩ C) = A ∩ B ∩ C := by
      ext x; simp only [Finset.mem_inter]; tauto
    have e3 : ((A ∩ B) ∪ (B ∩ C)).card ≤ B.card :=
      Finset.card_le_card (fun x hx => by simp only [Finset.mem_union, Finset.mem_inter] at hx; tauto)
    rw [e2] at e; omega
  have rC : (A ∩ C).card + (B ∩ C).card ≤ C.card + (A ∩ B ∩ C).card := by
    have e := Finset.card_union_add_card_inter (A ∩ C) (B ∩ C)
    have e2 : (A ∩ C) ∩ (B ∩ C) = A ∩ B ∩ C := by
      ext x; simp only [Finset.mem_inter]; tauto
    have e3 : ((A ∩ C) ∪ (B ∩ C)).card ≤ C.card :=
      Finset.card_le_card (fun x hx => by simp only [Finset.mem_union, Finset.mem_inter] at hx; tauto)
    rw [e2] at e; omega
  have pAB : 0 < (A ∪ B).card := Finset.card_pos.mpr (hA.mono Finset.subset_union_left)
  have pBC : 0 < (B ∪ C).card := Finset.card_pos.mpr (hB.mono Finset.subset_union_left)
  have pAC : 0 < (A ∪ C).card := Finset.card_pos.mpr (hA.mono Finset.subset_union_left)
  have eAB : ((A ∪ B).card : ℝ) = A.card + B.card - (A ∩ B).card := by
    rw [eq_sub_iff_add_eq]; exact_mod_cast uAB
  have eBC : ((B ∪ C).card : ℝ) = B.card + C.card - (B ∩ C).card := by
    rw [eq_sub_iff_add_eq]; exact_mod_cast uBC
  have eAC : ((A ∪ C).card : ℝ) = A.card + C.card - (A ∩ C).card := by
    rw [eq_sub_iff_add_eq]; exact_mod_cast uAC
  have pAB' : (0 : ℝ) < (A ∪ B).card := by exact_mod_cast pAB
  have pBC' : (0 : ℝ) < (B ∪ C).card := by exact_mod_cast pBC
  have pAC' : (0 : ℝ) < (A ∪ C).card := by exact_mod_cast pAC
  rw [eAB, eBC, eAC] at *
  have s1' : ((A ∩ B ∩ C).card : ℝ) ≤ (A ∩ B).card := by exact_mod_cast s1
  have s2' : ((A ∩ B ∩ C).card : ℝ) ≤ (B ∩ C).card := by exact_mod_cast s2
  have s3' : ((A ∩ B ∩ C).card : ℝ) ≤ (A ∩ C).card := by exact_mod_cast s3
  have rA' : ((A ∩ B).card : ℝ) + (A ∩ C).card ≤ A.card + (A ∩ B ∩ C).card := by exact_mod_cast rA
  have rB' : ((A ∩ B).card : ℝ) + (B ∩ C).card ≤ B.card + (A ∩ B ∩ C).card := by exact_mod_cast rB
  have rC' : ((A ∩ C).card : ℝ) + (B ∩ C).card ≤ C.card + (A ∩ B ∩ C).card := by exact_mod_cast rC
  exact OMA.Aux_mo_18084.real_ineq _ _ _ _ _ _ ((A ∩ B ∩ C).card) (Nat.cast_nonneg _)
    s1' s2' s3' (by linarith) (by linarith) (by linarith) pAB' pBC' pAC'
