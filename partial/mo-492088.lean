import OMAStatements.S_mo_492088
-- ID: mo-492088
-- UTC: 2026-12-26T12:47:20Z
-- SHA: b2e0813a0e96b41520f949767802ba764a1de428
-- Model: GPT-6
-- A fixed open condition eventually cannot decide the same node for two
-- different branches. This does not give countably many histories per level.
open OMA.S_mo_492088
universe u

theorem OMA.partial_1 (h : CohenForcesKurepaTree.{u}) :
    ∃ B : BranchIndex.{u} → Level.{u} → CohenNat,
      ∀ i j, i ≠ j → ∀ U : Set CantorSpace, IsOpen U → U.Nonempty →
        ∃ a : Level.{u}, ∀ b, a < b → ∀ k,
          ¬ (U ⊆ (B i b).decides k ∧ U ⊆ (B j b).decides k) := by
  obtain ⟨T, B, hc, hd⟩ := h
  refine ⟨B, ?_⟩
  intro i j hij U ho hu
  obtain ⟨x, hx, a, m, n, hmn, hm, hn⟩ := (hd i j hij).inter_open_nonempty U ho hu
  refine ⟨a, ?_⟩
  rintro b hab k ⟨hi, hj⟩
  have hv := (ho.inter ((B i a).open_decides m)).inter ((B j a).open_decides n)
  obtain ⟨y, ⟨⟨hy, ym⟩, yn⟩, yd⟩ :=
    (T.pred a b hab k).dense_decides.inter_open_nonempty _ hv ⟨x, ⟨hx, hm⟩, hn⟩
  obtain ⟨l, hl⟩ := Set.mem_iUnion.mp yd
  exact hmn ((hc i a b hab l k m y (hi hy) hl ym).symm.trans
    (hc j a b hab l k n y (hj hy) hl yn))
