import OMAStatements.S_mo_156195
-- ID: mo-156195
-- UTC: 2026-12-26T15:58:06Z
-- SHA: 09694040e7ae49fde022bf47ce8d6a3911f040a1
-- Model: GPT-6
-- Isotopy preserves order type. Counting the exceptional isotopy classes remains open.
open OMA.S_mo_156195

theorem OMA.partial_1 {n : ℕ} {p q : Configuration n} (h : sameConfiguration p q) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      (0 < orientation (p.val i) (p.val j) (p.val k) ↔
       0 < orientation (q.val (σ i)) (q.val (σ j)) (q.val (σ k))) := by
  obtain ⟨σ, γ, hg⟩ := h
  refine ⟨σ, ?_⟩
  intro i j k hij hik hjk
  let f := fun t : unitInterval => orientation (γ t i) (γ t j) (γ t k)
  have hc : Continuous f := by unfold f orientation; fun_prop
  have aux (a b : unitInterval) (ha : 0 < f a) : 0 < f b := by
    by_contra! hb
    obtain ⟨t, ht⟩ := intermediate_value_univ b a hc ⟨hb, ha.le⟩
    exact (show Generic (γ t) from hg t).2 i j k hij hik hjk ht
  simpa [f] using (show 0 < f 0 ↔ 0 < f 1 from ⟨aux 0 1, aux 1 0⟩)
