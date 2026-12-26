import OMAStatements.S_arxiv_2204_04299
import Mathlib
-- ID: arxiv-2204.04299
-- UTC: 2026-12-26T10:26:47Z
-- SHA: d7e06dabf84670dd0e9400b13d0ce53fbc1339ec
-- Model: GPT-6
-- Necessity holds without parity assumptions. Sufficiency still requires
-- finding a realization of d-k whose complement contains the matchings.
open OMA.S_arxiv_2204_04299

theorem OMA.partial_1 {n k : ℕ} {d : Fin n → ℕ}
    (h : ∃ G : SimpleGraph (Fin n), IsRealization G d ∧ HasDisjointOneFactors G k) :
    (∀ i, k ≤ d i) ∧ IsGraphic (fun i => d i - k) := by
  obtain ⟨G, hg, M, hm, hp⟩ := h
  let U := ⨆ i, M i
  have sub (v : Fin n) : U.neighborSet v ⊆ G.neighborSet v := by
    intro w hw
    obtain ⟨i, hi⟩ := SimpleGraph.iSup_adj.mp hw
    exact (hm i).1 hi
  have card (v : Fin n) : (U.neighborSet v).ncard = k := by
    choose f hf using fun i => ((hm i).2 v).exists
    have inj : Function.Injective f := by
      intro i j hij
      by_contra hne
      exact SimpleGraph.disjoint_left.mp (hp hne) v (f i) (hf i) (hij.symm ▸ hf j)
    have eq : U.neighborSet v = Set.range f := by
      ext w
      constructor
      · intro hw
        obtain ⟨i, hi⟩ := SimpleGraph.iSup_adj.mp hw
        exact ⟨i, ((hm i).2 v).unique (hf i) hi⟩
      · rintro ⟨i, rfl⟩
        exact SimpleGraph.iSup_adj.mpr ⟨i, hf i⟩
    rw [eq, Set.ncard_range_of_injective inj]
    simp
  constructor
  · intro v
    simpa only [card, hg v] using Set.ncard_le_ncard (sub v)
  · refine ⟨G \ U, ?_⟩
    intro v
    rw [SimpleGraph.neighborSet_sdiff, Set.ncard_sdiff (sub v), card, hg v]
