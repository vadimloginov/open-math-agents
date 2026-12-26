import OMAStatements.S_arxiv_2606_25094
import Mathlib
-- ID: arxiv-2606.25094
-- UTC: 2026-12-26T12:39:13Z
-- SHA: 54ff370a6ae9a27753b771bde97238d17b3bd572
-- Model: GPT-6
-- Averaging preserves both moment estimates. Individual asymptotics
-- and the conductor-one estimates remain to be established.
open OMA.S_arxiv_2606_25094

theorem OMA.partial_1 {q : ℕ} (f : DirichletCharacter ℂ q → ℝ)
    (ε E : ℝ) (hne : Nonempty {χ : DirichletCharacter ℂ q // χ.IsPrimitive})
    (h : ∀ χ, χ.IsPrimitive → HasRelativeError ε (f χ) E) :
    HasRelativeError ε (primitiveMean f) E := by
  classical
  let I := {χ : DirichletCharacter ℂ q // χ.IsPrimitive}
  let _ : Nonempty I := hne
  let _ : Fintype I := Fintype.ofFinite I
  have hc : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold HasRelativeError primitiveMean
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, div_right_comm,
    Finset.sum_div, div_sub_one hc.ne', abs_div, abs_of_pos hc, div_lt_iff₀ hc]
  have hs : (∑ i : I, |f i.val / E - 1|) < ∑ _i : I, ε :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => h i.val i.property
  have ht := lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) hs
  rw [Finset.sum_sub_distrib] at ht
  simpa [mul_comm] using ht

