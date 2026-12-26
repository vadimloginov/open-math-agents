import OMAStatements.S_arxiv_2502_04540
import Mathlib
-- ID: arxiv-2502.04540
-- UTC: 2026-12-26T13:02:19Z
-- SHA: 1d2bce977fad7a4c3d256bd105b557485cc8b0a4
-- Model: GPT-6
-- Strong play can be tested once per round on connected graphs.
-- The missing step is reducing an arbitrary finite team to one cop
-- for finitely presented groups. The weak game also remains open.
open OMA.S_arxiv_2502_04540

theorem OMA.partial_1 {V : Type*} (Γ : SimpleGraph V) (hc : Γ.Connected) (k : ℕ) :
    StrongWin Γ k ↔
    0 < k ∧ ∀ base : V, ∃ a : ℕ, 0 < a ∧
      ∀ b : ℕ, 0 < b → ∃ d : ℕ, 0 < d ∧ ∀ R : ℕ, 0 < R →
        ∃ s : CopStrategy Γ k, ∀ start : V, ∀ r : ℕ → Move Γ, LegalMoves b start r →
          let c := fun (i : Fin k) (t : ℕ) => s.move start ((List.range t).map r) i
          (∀ i, LegalMoves a (s.initial i) (c i)) ∧
          ((∃ t i, Γ.dist (c i t).arrival (r t).departure ≤ d) ∨
            ∃ T : ℕ, ∀ t ≥ T, R < Γ.dist base (r t).departure) := by
  classical
  constructor
  · rintro ⟨hk, h⟩
    refine ⟨hk, fun v => ?_⟩
    obtain ⟨a, ha, f⟩ := h v
    refine ⟨a, ha, fun b hb => ?_⟩
    obtain ⟨d, hd, g⟩ := f b hb
    refine ⟨d + a + b, by omega, fun R hR => ?_⟩
    obtain ⟨s, hs⟩ := g R hR
    refine ⟨s, fun u r hr => ?_⟩
    let c := fun (i : Fin k) (t : ℕ) => s.move u ((List.range t).map r) i
    obtain ⟨hl, hw⟩ := hs u r hr
    refine ⟨hl, ?_⟩
    change Captured d u r c ∨ EventuallyDefends v R r at hw
    rcases hw with ⟨t, i, ht⟩ | ⟨T, ht⟩
    · left
      refine ⟨t, i, ?_⟩
      change Γ.dist (c i t).arrival (r t).departure ≤ _
      rcases ht with ⟨x, hx, hdist⟩ | ⟨x, hx, hdist⟩
      · rw [← (hr t).1] at hdist
        have h1 : Γ.dist x (c i t).arrival ≤ a :=
          (SimpleGraph.dist_le ((c i t).walk.dropUntil x hx)).trans
            (((c i t).walk.length_dropUntil_le_length hx).trans (hl i t).2)
        rw [SimpleGraph.dist_comm] at h1
        exact (hc.dist_triangle (v := x)).trans ((Nat.add_le_add h1 hdist).trans (by omega))
      · have h1 : Γ.dist (r t).departure x ≤ b :=
          (SimpleGraph.dist_le ((r t).walk.takeUntil x hx)).trans
            (((r t).walk.length_takeUntil_le_length hx).trans (hr t).2)
        rw [SimpleGraph.dist_comm] at h1
        exact (hc.dist_triangle (v := x)).trans ((Nat.add_le_add hdist h1).trans (by omega))
    · exact Or.inr ⟨T, fun t hT => ht t hT _ (r t).walk.start_mem_support⟩
  · rintro ⟨hk, h⟩
    refine ⟨hk, fun v => ?_⟩
    obtain ⟨a, ha, f⟩ := h v
    refine ⟨a, ha, fun b hb => ?_⟩
    obtain ⟨d, hd, g⟩ := f b hb
    refine ⟨d, hd, fun R hR => ?_⟩
    obtain ⟨s, hs⟩ := g (R + b) (by omega)
    refine ⟨s, fun u r hr => ?_⟩
    obtain ⟨hl, hw⟩ := hs u r hr
    refine ⟨hl, ?_⟩
    rcases hw with ⟨t, i, ht⟩ | ⟨T, ht⟩
    · exact Or.inl ⟨t, i, Or.inr ⟨_, (r t).walk.start_mem_support, ht⟩⟩
    · right
      refine ⟨T, fun t hT x hx => ?_⟩
      have h1 : Γ.dist (r t).departure x ≤ b :=
        (SimpleGraph.dist_le ((r t).walk.takeUntil x hx)).trans
          (((r t).walk.length_takeUntil_le_length hx).trans (hr t).2)
      rw [SimpleGraph.dist_comm] at h1
      have h2 := (ht t hT).trans_le (hc.dist_triangle (v := x))
      omega


