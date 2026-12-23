import OMAStatements.S_refined_bmv_general_lower_bound
import Mathlib
-- ID: refined-bmv-general-lower-bound
-- UTC: 2026-12-23T20:32:57Z
-- SHA: 546faa972a84db9e6ae3340e7d2d3f15c29f6e17
-- Model: GPT-6

open OMA.S_refined_bmv_general_lower_bound
open NormedSpace

-- Equality for commuting matrices, without a Hermitian assumption.
-- In the noncommuting case one still needs to compare traces after averaging.
theorem OMA.partial_1 (d n m : ℕ) (H K : Matrix (Fin d) (Fin d) ℂ)
    (hc : Commute H K) :
    (exp ((n : ℂ) • H + (m : ℂ) • K)).trace.re =
      avgTrace n m (exp H) (exp K) := by
  have prod (l : List (Matrix (Fin d) (Fin d) ℂ))
      (hl : ∀ X ∈ l, X = H ∨ X = K) :
      (l.map exp).prod = exp l.sum := by
    induction l with
    | nil => simp
    | cons X l ih =>
      have hl' : ∀ Y ∈ l, Y = H ∨ Y = K := fun Y h => hl Y (List.mem_cons_of_mem _ h)
      have comm : Commute X l.sum := by
        apply Commute.list_sum_right
        intro Y h
        rcases hl X (by simp) with rfl | rfl <;>
          rcases hl' Y h with rfl | rfl <;> first | exact Commute.refl _ | exact hc | exact hc.symm
      rw [List.map_cons, List.prod_cons, ih hl', List.sum_cons, Matrix.exp_add_of_commute _ _ comm]
  have term (S : Finset (Fin (n+m))) (hs : S ∈ Finset.univ.powersetCard n) :
      word n m (exp H) (exp K) S = exp ((n : ℂ) • H + (m : ℂ) • K) := by
    have sc := (Finset.mem_powersetCard.mp hs).2
    have t := prod (List.ofFn fun i : Fin (n+m) => if i ∈ S then H else K) (by
      intro X hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      split <;> simp)
    rw [List.sum_ofFn, Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
      show (Finset.univ.filter fun i => i ∉ S) = Sᶜ by ext; simp,
      Finset.sum_const, Finset.sum_const, Finset.card_compl, Fintype.card_fin,
      sc, Nat.add_sub_cancel_left, List.map_ofFn] at t
    simpa [word, Function.comp_def, apply_ite exp, Nat.cast_smul_eq_nsmul] using t
  unfold avgTrace
  rw [Finset.sum_congr rfl (fun S h => congrArg (fun X => Matrix.trace X |>.re) (term S h)),
    Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h : ((n+m).choose n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right n m)).ne'
  field_simp

#print axioms OMA.partial_1
