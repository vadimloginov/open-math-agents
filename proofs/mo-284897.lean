import OMAStatements.S_mo_284897
import Mathlib

-- Problem: mo-284897
-- Upstream: https://mathoverflow.net/questions/284897
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_284897
open Polynomial

theorem sv (n : ℕ) : ∀ P : ℝ[X], P ≠ 0 → P.support.card = n → P.signVariations + 1 ≤ n := by
  induction n with
  | zero =>
    intro P hP h
    rw [Finset.card_eq_zero, support_eq_empty] at h
    exact absurd h hP
  | succ n ih =>
    intro P hP h
    by_cases he : P.eraseLead = 0
    · have := P.eraseLead_add_monomial_natDegree_leadingCoeff
      rw [he, zero_add] at this
      rw [← this, signVariations_monomial]; omega
    · have h1 := ih P.eraseLead he (card_support_eraseLead' h)
      have h2 := signVariations_le_eraseLead_succ (P := P)
      omega

theorem pos : ∀ (k : ℕ) (x : Fin k → ℝ) (a : Fin k → ℕ),
      (∀ i, 0 < x i) → StrictMono x → StrictMono a →
      0 < (Matrix.of fun i j : Fin k => (x i) ^ (a j)).det := by
  intro k
  induction k with
  | zero => intro x a _ _ _; simp
  | succ k ih =>
    intro x a hx hxm ham
    set c : Fin (k+1) → ℝ := fun j => (-1) ^ ((Fin.last k : ℕ) + (j : ℕ)) *
      (Matrix.of fun (i : Fin k) (l : Fin k) => x (Fin.castSucc i) ^ a (j.succAbove l)).det with hc
    set Q : ℝ[X] := ∑ j, monomial (a j) (c j) with hQ
    have heval : ∀ t : ℝ, Q.eval t =
        (Matrix.of fun i j : Fin (k+1) => (Function.update x (Fin.last k) t i) ^ (a j)).det := by
      intro t
      rw [Matrix.det_succ_row _ (Fin.last k), hQ, eval_finsetSum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [eval_monomial, hc]
      simp only [Matrix.of_apply, Function.update_self]
      have : (Matrix.of fun i j : Fin (k+1) =>
          (Function.update x (Fin.last k) t i) ^ (a j)).submatrix (Fin.last k).succAbove j.succAbove
          = Matrix.of fun (i : Fin k) (l : Fin k) => x (Fin.castSucc i) ^ a (j.succAbove l) := by
        ext i l
        simp [Fin.succAbove_last]
      rw [this]; ring
    have hc_last : c (Fin.last k) =
        (Matrix.of fun (i l : Fin k) => (x (Fin.castSucc i)) ^ (a (Fin.castSucc l))).det := by
      simp [hc, Fin.succAbove_last, ← two_mul]
    have hcpos : 0 < c (Fin.last k) := by
      rw [hc_last]
      exact ih (x ∘ Fin.castSucc) (a ∘ Fin.castSucc) (fun i => hx _)
        (hxm.comp Fin.strictMono_castSucc) (ham.comp Fin.strictMono_castSucc)
    have hcoeff : Q.coeff (a (Fin.last k)) = c (Fin.last k) := by
      rw [hQ, finsetSum_coeff]
      simp only [coeff_monomial]
      rw [Finset.sum_eq_single (Fin.last k)]
      · simp
      · intro j _ hj; rw [if_neg (fun h => hj (ham.injective h))]
      · simp
    have hQ0 : Q ≠ 0 := fun h => by rw [h] at hcoeff; simp at hcoeff; linarith
    have hdeg : Q.natDegree = a (Fin.last k) := by
      apply le_antisymm
      · rw [hQ]
        exact natDegree_sum_le_of_forall_le _ _ fun j _ =>
          (natDegree_monomial_le _).trans (ham.monotone (Fin.le_last j))
      · exact le_natDegree_of_ne_zero (by rw [hcoeff]; exact hcpos.ne')
    have hlc : 0 < Q.leadingCoeff := by rw [leadingCoeff, hdeg, hcoeff]; exact hcpos
    have hsupp : Q.support.card ≤ k + 1 := by
      have : Q.support ⊆ Finset.univ.image a := by
        intro n hn
        by_contra hna
        rw [mem_support_iff] at hn
        apply hn
        rw [hQ, finsetSum_coeff]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [coeff_monomial, if_neg]
        rintro rfl; exact hna (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      calc _ ≤ (Finset.univ.image a).card := Finset.card_le_card this
        _ ≤ _ := by
          simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin (k+1)))) (f := a)
    have hroots : Q.roots.countP (0 < ·) ≤ k := by
      have h1 := Q.roots_countP_pos_le_signVariations
      have h2 := sv _ Q hQ0 rfl
      omega
    have hgoal : Q.eval (x (Fin.last k)) =
        (Matrix.of fun i j : Fin (k+1) => (x i) ^ (a j)).det := by
      rw [heval, Function.update_eq_self]
    rw [← hgoal]
    by_contra hneg
    rw [not_lt] at hneg
    obtain ⟨t, ht1, ht0⟩ : ∃ t, x (Fin.last k) ≤ t ∧ Q.eval t = 0 := by
      by_cases hd : 0 < Q.degree
      · have := tendsto_atTop_of_leadingCoeff_nonneg Q hd hlc.le
        obtain ⟨T, hT1, hT2⟩ := ((this.eventually_gt_atTop 0).and
          (Filter.eventually_ge_atTop (x (Fin.last k)))).exists
        have := intermediate_value_Icc hT2 Q.continuous.continuousOn
          (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hneg, hT1.le⟩)
        obtain ⟨t, ht, h0⟩ := this
        exact ⟨t, ht.1, h0⟩
      · have := eq_C_of_degree_le_zero (not_lt.mp hd)
        exfalso
        rw [this] at hneg hlc; simp at hneg hlc; linarith
    set y := Function.update x (Fin.last k) t with hy
    have hy_root : ∀ i, Q.eval (y i) = 0 := by
      intro i
      by_cases hi : i = Fin.last k
      · rw [hi]; simp [y, ht0]
      · have : y i = x i := Function.update_of_ne hi _ _
        rw [this, heval]
        apply Matrix.det_zero_of_row_eq hi
        ext j; simp [Function.update_of_ne hi]
    have hy_mono : StrictMono y := by
      intro i j hij
      have hi : i ≠ Fin.last k := (hij.trans_le (Fin.le_last j)).ne
      simp only [y, Function.update_of_ne hi]
      by_cases hj : j = Fin.last k
      · subst hj; simp only [Function.update_self]; exact (hxm hij).trans_le ht1
      · simp only [Function.update_of_ne hj]; exact hxm hij
    have hy_pos : ∀ i, 0 < y i := by
      intro i
      by_cases hi : i = Fin.last k
      · subst hi; simp only [y, Function.update_self]; exact (hx _).trans_le ht1
      · simp only [y, Function.update_of_ne hi]; exact hx i
    have hcard : k + 1 ≤ Q.roots.countP (0 < ·) := by
      rw [Multiset.countP_eq_card_filter]
      calc k + 1 = (Finset.univ.image y).card := by
            rw [Finset.card_image_of_injective _ hy_mono.injective]; simp
        _ ≤ (Multiset.filter (0 < ·) Q.roots).toFinset.card := by
            apply Finset.card_le_card
            intro r hr
            obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hr
            rw [Multiset.mem_toFinset, Multiset.mem_filter, mem_roots hQ0]
            exact ⟨hy_root i, hy_pos i⟩
        _ ≤ _ := Multiset.toFinset_card_le _
    omega

end OMA.Aux_mo_284897

theorem OMA.solution : type_of% @OMA.S_mo_284897.main := OMA.Aux_mo_284897.pos
