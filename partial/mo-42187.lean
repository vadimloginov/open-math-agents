import OMAStatements.S_mo_42187
import Mathlib
-- ID: mo-42187
-- UTC: 2026-12-26T19:19:46Z
-- Source: 3e802617866c253890be72fc67b339806d4326d5
-- Model: GPT-6
-- Strict monotonicity forces every minimizer to be edge-minimal.
-- It remains to exclude nonplanar edge-minimal graphs from the minimum.
open SimpleGraph OMA.S_mo_42187

theorem OMA.partial_1 {n : ℕ} {G H : SimpleGraph (Fin n)}
    (hc : G.Connected) (hlt : H < G) : spanTreeCount H < spanTreeCount G := by
  classical
  unfold spanTreeCount
  refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
  refine ⟨fun T h => ⟨h.1.trans hlt.le, h.2⟩, fun h => hlt.not_ge ?_⟩
  intro u v huv
  have he : edge u v ≤ G := (edge_le_iff (G := G)).mpr (.inr huv)
  have ha : (edge u v).IsAcyclic := by
    simpa using isAcyclic_bot.sup_edge_of_not_reachable
      (show ¬ (⊥ : SimpleGraph (Fin n)).Reachable u v from mt reachable_bot.mp huv.ne)
  obtain ⟨T, ht, hg, ht'⟩ := hc.exists_isTree_le_of_le_of_isAcyclic he ha
  exact ((edge_le_iff (G := H)).mp (ht.trans (@h T ⟨hg, ht'⟩).1)).resolve_left huv.ne
