import OMAStatements.S_mo_511201
import Mathlib
-- ID: mo-511201
-- UTC: 2026-12-22T11:30:11Z
-- SHA: 602190867029b16d1727b2390b2f76ab9e998508
-- Model: GPT-6
-- Positive weighted equilibrium suffices at each vertex.
-- Still needed: construct the simple domain and embedded balanced segments.

open Set OMA.S_mo_511201
open scoped Manifold ContDiff

theorem OMA.partial_1 {d : ℕ} {N : Type} [TopologicalSpace N]
    [ChartedSpace (Euc d) N] [IsManifold (𝓡 d) ∞ N]
    (g : SmoothMetric d N) (ρ : N → ℝ)
    (H : ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
    (pos : V → N) (edge : V → V → ℝ → N),
    (∃ u v : V, G.Adj u v) ∧
    (∀ u : V, ∃ w : V, G.Adj u w) ∧
    Function.Injective pos ∧
    (∀ u : V, 0 < ρ (pos u)) ∧
    (∀ u v : V, G.Adj u v →
      IsGeodesicOn g (edge u v) 0 1 ∧
      edge u v 0 = pos u ∧
      edge u v 1 = pos v ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 < ρ (edge u v t)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, edge v u t = edge u v (1 - t))) ∧
    -- Embeddedness: open edges avoid vertices and distinct edges do not cross in their interiors.
    (∀ u v : V, G.Adj u v → ∀ t ∈ Ioo (0 : ℝ) 1, ∀ w : V, edge u v t ≠ pos w) ∧
    (∀ u v u' v' : V, G.Adj u v → G.Adj u' v' →
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ t' ∈ Ioo (0 : ℝ) 1,
      edge u v t = edge u' v' t' →
        (u = u' ∧ v = v' ∧ t = t') ∨ (u = v' ∧ v = u' ∧ t = 1 - t')) ∧
    (∀ u : V, ∃ h : ∀ w : {v // G.Adj u v}, edge u w.val 0 = pos u,
      ∃ c : {v // G.Adj u v} → ℝ, (∀ w, 0 < c w) ∧
        ∑ w : {v // G.Adj u v}, c w •
          (show TangentSpace (𝓡 d) (pos u) from (h w) ▸ vel (edge u w.val) 0) = 0)) :
    HasGeodesicNet g ρ := by
  obtain ⟨V, fv, G, dec, pos, edge, e, neigh, inj, hp, he, hv, hc, bal⟩ := H
  refine ⟨V, fv, G, pos, edge, e, neigh, inj, hp, he, hv, hc, ?_⟩
  intro u ξ _
  obtain ⟨h, c, cp, eq⟩ := bal u
  obtain ⟨v, hv'⟩ := neigh u
  letI : Nonempty {v // G.Adj u v} := ⟨⟨v, hv'⟩⟩
  let D (w : {v // G.Adj u v}) : TangentSpace (𝓡 d) (pos u) :=
    (h w) ▸ vel (edge u w.val) 0
  change ∑ w, c w • D w = 0 at eq
  by_contra hn
  have hp' (w : {v // G.Adj u v}) : 0 < g.inner (pos u) ξ (c w • D w) := by
    rw [map_smul, smul_eq_mul, g.symm]
    exact mul_pos (cp w) (lt_of_not_ge fun hw => hn ⟨w.val, w.property, h w, hw⟩)
  have ht := Finset.sum_pos (s := Finset.univ) (fun w _ => hp' w) Finset.univ_nonempty
  rw [← map_sum, eq, map_zero] at ht
  exact lt_irrefl _ ht
