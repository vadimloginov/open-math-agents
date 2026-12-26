import OMAStatements.S_arxiv_1907_05379
import Mathlib
-- ID: arxiv-1907.05379
-- UTC: 2026-12-26T12:08:09Z
-- SHA: 8cb4d0ab21612b6aa5dfa089a0a2b5e982f3d81d
-- Model: GPT-6
-- Stability under sample changes. This controls fluctuations but does
-- not determine the asymptotic mean or its leading constant.
open OMA.S_arxiv_1907_05379

theorem OMA.partial_1 (a b : ℝ × ℝ) {n m : ℕ}
    (x : Fin n → ℝ × ℝ) (y : Fin m → ℝ × ℝ) :
    longestChain a b x ≤ longestChain a b y +
      (Finset.univ.image x \ Finset.univ.image y).card := by
  classical
  unfold longestChain
  apply Finset.sup_le
  intro k hk
  obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨hsub, hab, ha, hb, hv⟩ := Finset.mem_filter.mp hY
  let T := Finset.univ.image y
  let Z := Y ∩ T
  have hz : Z ⊆ Y := Finset.inter_subset_left
  have hc : IsConvexChain a b Z := by
    refine ⟨hab, fun h => ha (hz h), fun h => hb (hz h), ?_⟩
    have hs : insert a (insert b (Z : Set (ℝ × ℝ))) ⊆
        insert a (insert b (Y : Set (ℝ × ℝ))) :=
      Set.insert_subset_insert (Set.insert_subset_insert (Finset.coe_subset.mpr hz))
    intro z h hmem
    exact hv z (hs h) (convexHull_mono (Set.sdiff_subset_sdiff_left hs) hmem)
  have he : Y \ Z ⊆ Finset.univ.image x \ T := by
    intro z h
    obtain ⟨hy, hn⟩ := Finset.mem_sdiff.mp h
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mp hsub hy,
      fun ht => hn (Finset.mem_inter.mpr ⟨hy, ht⟩)⟩
  apply le_trans (b := Z.card + (Y \ Z).card)
  · simp only [id_eq, add_comm Z.card, Finset.card_sdiff_add_card_eq_card hz, le_refl]
  refine Nat.add_le_add ?_ (Finset.card_le_card he)
  apply Finset.le_sup (f := id)
  exact Finset.mem_image.mpr ⟨Z, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, hc⟩, rfl⟩
