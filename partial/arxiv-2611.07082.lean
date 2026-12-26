import OMAStatements.S_arxiv_2611_07082
import Mathlib
-- ID: arxiv-2611.07082
-- UTC: 2026-12-26T17:49:59Z
-- SHA: d276b151ea3645ff9d1307ab21ae2de8233a9144
-- Model: GPT-6
-- The triangle-free case. Graphs containing triangles still require a partition argument.
open OMA.S_arxiv_2611_07082 Finset SimpleGraph
theorem OMA.partial_1 (ε : ℝ) (he : 0 < ε) (n : ℕ) (hn : 100 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (h : G.CliqueFree 3) :
    ∃ A : Finset (Fin n), A.card ≤ Aᶜ.card + 1 ∧ Aᶜ.card ≤ A.card + 1 ∧
        (edgesIn G A : ℝ) ≤ (425 / 6498 + ε) * n ^ 2 ∧
        (edgesIn G Aᶜ : ℝ) ≤ (425 / 6498 + ε) * n ^ 2 := by
  classical
  have bound (s : Finset (Fin n)) (hs : 2*s.card ≤ n+1) :
      (edgesIn G s : ℝ) ≤ (425 / 6498 + ε) * n ^ 2 := by
    have hc : (G.induce (s : Set (Fin n))).CliqueFree (2+1) :=
      h.comap (Embedding.induce _).isContained
    have t := hc.card_edgeFinset_le
    rw [← card_filter_edgeFinset_toFinset_subset] at t
    have hz : (s.card % 2).choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp only [Finset.coe_sort_coe, Fintype.card_coe, hz, add_zero, show 2-1=1 by decide, mul_one,
      Finset.subset_iff, Sym2.mem_toFinset] at t
    have ht : 4 * edgesIn G s ≤ s.card ^ 2 := by unfold edgesIn; omega
    have a : 4 * (edgesIn G s : ℝ) ≤ (s.card : ℝ)^2 := by exact_mod_cast ht
    have b : 2 * (s.card : ℝ) ≤ n+1 := by exact_mod_cast hs
    have c : (100 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [sq_le_sq₀ (by positivity) (by positivity) |>.mpr b,
      mul_nonneg he.le (sq_nonneg (n : ℝ)), mul_nonneg (sub_nonneg.mpr c) (Nat.cast_nonneg (α := ℝ) n)]
  obtain ⟨A, _, ha⟩ := exists_subset_card_eq (show n/2 ≤ (univ : Finset (Fin n)).card by simp; omega)
  have hc := card_compl A
  rw [Fintype.card_fin] at hc
  exact ⟨A, by omega, by omega, bound A (by omega), bound Aᶜ (by omega)⟩
