import OMAStatements.S_mo_368175
import Mathlib
-- ID: mo-368175
-- UTC: 2026-12-22T19:06:47Z
-- Source: b347485f88b7f576d040e3fba66f5062e1eb1fa1
-- Model: GPT-6
-- The sphere clause follows from the general clause. Surjective embeddings
-- preserve the triangulation with its original parameters. For a proper
-- image one still needs to triangulate the complement compatibly.

open OMA.S_mo_368175
open scoped Manifold ContDiff

theorem OMA.partial_1 :
    (type_of% @OMA.S_mo_368175.main) ↔
    (∀ (s : ℕ) (S : Type) [TopologicalSpace S] [T2Space S] [CompactSpace S]
      [ChartedSpace (E s) S] [IsManifold 𝓘(ℝ, E s) ∞ S], ExtendsFrom s S) := by
  exact ⟨fun h => h.1, fun h => ⟨h, fun s => h s ↥(Metric.sphere (0 : E (s + 1)) 1)⟩⟩

theorem OMA.partial_2 {s n : ℕ} {S M : Type}
    [TopologicalSpace S] [ChartedSpace (E s) S] [IsManifold 𝓘(ℝ, E s) ∞ S]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {e : S → M} (he : Topology.IsEmbedding e) (hs : Function.Surjective e)
    (hc : ContMDiff 𝓘(ℝ, E s) 𝓘(ℝ, E n) ∞ e)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E s) 𝓘(ℝ, E n) e x))
    {v : ℕ} {K : ComplexOn v} {h : ↥(realization K) ≃ₜ S}
    (ht : SmoothTriangulation s K h) :
    ∃ (w : ℕ) (L : ComplexOn w) (g : ↥(realization L) ≃ₜ M) (j : Fin v ↪ Fin w),
      SmoothTriangulation n L g ∧ (∀ σ ∈ K.faces, σ.map j ∈ L.faces) ∧
      ∀ x : ↥(realization K), ∃ y : ↥(realization L),
        (∀ i, y.val i = ∑ k : Fin v, if j k = i then x.val k else 0) ∧ g y = e (h x) := by
  refine ⟨v, K, h.trans (he.toHomeomorphOfSurjective hs), Function.Embedding.refl _, ?_, ?_, ?_⟩
  · intro d j hj
    obtain ⟨U, F, ho, hu, hb, hd, hinj, hx⟩ := ht d j hj
    refine ⟨U, e ∘ F, ho, hu, he.comp hb, hc.comp_contMDiffOn hd, ?_, ?_⟩
    · intro t hU
      rw [mfderiv_comp t ((hc (F t)).mdifferentiableAt (by simp))
        ((hd.contMDiffAt (ho.mem_nhds hU)).mdifferentiableAt (by simp))]
      exact (hi (F t)).comp (hinj t hU)
    · intro t hst
      obtain ⟨x, hval, heq⟩ := hx t hst
      exact ⟨x, hval, congrArg e heq⟩
  · intro σ hσ
    simpa using hσ
  · intro x
    exact ⟨x, fun i => by simp, rfl⟩
