import OMAStatements.S_arxiv_2609_15591
import Mathlib
-- ID: arxiv-2609.15591
-- UTC: 2026-12-26T12:04:42Z
-- SHA: 8cb4d0ab21612b6aa5dfa089a0a2b5e982f3d81d
-- Model: GPT-6
-- A sufficient test by signed walk counts. Existence of a signing passing
-- the test for each Ramanujan graph remains unproved.
open OMA.S_arxiv_2609_15591

theorem OMA.partial_1 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (σ : V → V → ℝ) (hs : IsSigning G σ) (k : ℕ) (hk : k ≠ 0)
    (h : ∀ i, ∑ j, |(signedAdj G σ ^ k) i j| ≤
      (2 * Real.sqrt ((d : ℝ) - 1)) ^ k) :
    ∃ τ : V → V → ℝ, IsSigning G τ ∧
      ∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (signedAdj G τ)) μ →
        |μ| ≤ 2 * Real.sqrt ((d : ℝ) - 1) := by
  refine ⟨σ, hs, ?_⟩
  intro μ hm
  have hp := hm.pow k
  rw [← Matrix.toLin'_pow] at hp
  obtain ⟨i, hi⟩ := eigenvalue_mem_ball hp
  rw [Metric.mem_closedBall, Real.dist_eq] at hi
  simp only [Real.norm_eq_abs] at hi
  apply le_of_pow_le_pow_left₀ hk (by positivity)
  rw [← abs_pow]
  apply le_trans _ (h i)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  exact (abs_sub_abs_le_abs_sub _ _).trans hi |>.trans (le_refl _) |> fun e => sub_le_iff_le_add.mp e
