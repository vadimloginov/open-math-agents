import OMAStatements.S_arxiv_2610_22151
import Mathlib
-- ID: arxiv-2610.22151
-- UTC: 2026-12-26T14:20:53Z
-- SHA: f9b75d095ae9a96a8d0d1960ff6ab437c5196a7b
-- Model: GPT-6
-- Nonnegativity for every subspace gives the equal-partition case.
-- Comparing distinct Specht modules under dominance remains open here.
theorem OMA.partial_1 (n : ℕ) (w : Fin n → Fin n → ℝ)
    (hw : ∀ i j, i < j → 0 ≤ w i j)
    (V : Submodule ℝ ((Fin n → Fin n) → ℝ)) :
    0 ≤ sInf {r : ℝ | ∃ x ∈ V, x ≠ 0 ∧ r =
      (∑ i : Fin n, ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => i < j),
        w i j * ∑ t : Fin n → Fin n, x t * (x t - x (t ∘ Equiv.swap i j))) /
      (∑ t : Fin n → Fin n, (x t)^2)} := by
  suffices h : ∀ S : Set ℝ, (∀ a ∈ S, 0 ≤ a) → 0 ≤ sInf S by
    apply h
    rintro _ ⟨x, _, _, rfl⟩
    refine div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj =>
      mul_nonneg (hw i j (Finset.mem_filter.mp hj).2) ?_) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    let e := (Equiv.swap i j).arrowCongr (Equiv.refl (Fin n))
    have he : (∑ t, (x (t ∘ Equiv.swap i j))^2) = ∑ t, (x t)^2 :=
      Equiv.sum_comp e (fun t => (x t)^2)
    have hsq : 0 ≤ ∑ t, (2 * (x t * (x t - x (t ∘ Equiv.swap i j))) +
        (x (t ∘ Equiv.swap i j))^2 - (x t)^2) := by
      apply Finset.sum_nonneg
      intro t _
      nlinarith [sq_nonneg (x t - x (t ∘ Equiv.swap i j))]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, he] at hsq
    linarith
  intro S hs
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h, Real.sInf_empty]
  exact le_csInf h hs
