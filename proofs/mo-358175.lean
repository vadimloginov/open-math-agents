import OMAStatements.S_mo_358175
import Mathlib

-- Problem: mo-358175
-- Upstream: https://mathoverflow.net/questions/358175
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_358175
open Polynomial

theorem cauchy (p : ℕ) (d : Fin (p + 1) → ℝ) (hd : Function.Injective d)
    (hpos : ∀ i j : Fin (p + 1), ((i.val : ℝ)) + d j ≠ 0) :
    (Matrix.of fun i j : Fin (p + 1) => (1 : ℝ) / ((i.val : ℝ) + d j)).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  set N : ℝ[X] := ∑ j, C (v j) * ∏ l ∈ Finset.univ.erase j, (X + C (d l)) with hN
  have hev : ∀ t, N.eval t = ∑ j, v j * ∏ l ∈ Finset.univ.erase j, (t + d l) := by
    intro t; simp [N, eval_finsetSum, eval_prod]
  have hdegN : N.natDegree ≤ p := by
    refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    refine (natDegree_C_mul_le _ _).trans ?_
    refine (natDegree_prod_le _ _).trans ?_
    refine (Finset.sum_le_sum fun l _ => (natDegree_X_add_C (d l)).le).trans ?_
    simp
  have hroot : ∀ i : Fin (p + 1), N.eval (i.val : ℝ) = 0 := by
    intro i
    have h := congrFun hv i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h
    rw [hev]
    calc ∑ j, v j * ∏ l ∈ Finset.univ.erase j, ((i.val : ℝ) + d l)
        = ∑ j, (∏ l, ((i.val : ℝ) + d l)) * (1 / ((i.val : ℝ) + d j) * v j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
          have := hpos i j
          field_simp
      _ = 0 := by rw [← Finset.mul_sum, h, mul_zero]
  have hinj : Function.Injective (fun i : Fin (p + 1) => (i.val : ℝ)) := by
    intro i j h
    have h' : (i.val : ℝ) = (j.val : ℝ) := h
    exact Fin.ext (by exact_mod_cast h')
  have hN0 : N = 0 :=
    eq_zero_of_natDegree_lt_card_of_eval_eq_zero N hinj hroot (by simp; omega)
  apply hv0
  funext j
  have h := hev (-d j)
  rw [hN0, eval_zero, Finset.sum_eq_single j] at h
  · have hne : ∏ l ∈ Finset.univ.erase j, (-d j + d l) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro l hl h0
      exact (Finset.mem_erase.mp hl).1 (hd (by linarith))
    simpa [hne] using h.symm
  · intro m _ hm
    rw [Finset.prod_eq_zero (i := j) (Finset.mem_erase.mpr ⟨fun h => hm h.symm, Finset.mem_univ _⟩)
      (by simp), mul_zero]
  · simp

end OMA.Aux_mo_358175

theorem OMA.solution : type_of% @OMA.S_mo_358175.main := by
  intro p β hβ hint
  have key := OMA.Aux_mo_358175.cauchy p
    (fun j => if j.val = 0 then β + 1 else (j.val : ℝ) + 1) ?_ ?_
  · convert key using 2
    ext i j
    simp only [Matrix.of_apply]
    split_ifs <;> ring
  · intro j l h
    simp only at h
    apply Fin.ext
    split_ifs at h with h1 h2 h2
    · omega
    · exact absurd (show β = ((l.val : ℤ) : ℝ) by push_cast; linarith) (hint _)
    · exact absurd (show β = ((j.val : ℤ) : ℝ) by push_cast; linarith) (hint _)
    · have : (j.val : ℝ) = l.val := by linarith
      exact_mod_cast this
  · intro i j
    split_ifs <;> positivity
