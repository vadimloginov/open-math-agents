import OMAStatements.S_mo_285532

-- ID: mo-285532
-- UTC: 2026-12-25T21:11:46Z
-- SHA: 25b533fde5709c32f491cc126d2c74a38b1aef12
-- Model: GPT-6
-- Missing: produce knots with uniformly bounded spanning genus and
-- unbounded crossing costs, and one genus-one witness excluding costs ≤ 3.
open OMA.S_mo_285532

theorem OMA.partial_1 :
    ((∃ g : ℕ, ∀ B : ℕ, ∃ u, Realized g u ∧ B < u) ∧
     (∃ u, Realized 1 u ∧ 3 < u) ∧
     (∀ B : ℕ, ∃ g u, Realized g u ∧ 2 * g + B < u)) ↔
    (∃ G : ℕ, ∀ B : ℕ, ∃ K d m, Knot K ∧ Spans K d ∧ d ≤ G ∧
      UnknotsIn K m ∧ ∀ j ≤ B, ¬ UnknotsIn K j) ∧
    (∃ K m, Knot K ∧ Spans K 1 ∧ ¬ Spans K 0 ∧ UnknotsIn K m ∧
      ∀ j ≤ 3, ¬ UnknotsIn K j) := by
  classical
  constructor
  · rintro ⟨⟨g, h⟩, ⟨u, ⟨K, k, s, t⟩, hu⟩, _⟩
    refine ⟨⟨g, ?_⟩, K, u, k, s.1, fun h0 => Nat.not_succ_le_zero 0 (s.2 h0),
      t.1, fun j hj hj' => (not_le_of_gt hu) (le_trans (t.2 hj') hj)⟩
    intro B
    obtain ⟨v, ⟨L, l, a, b⟩, hv⟩ := h B
    exact ⟨L, g, v, l, a.1, le_rfl, b.1, fun j hj hj' =>
      (not_le_of_gt hv) (le_trans (b.2 hj') hj)⟩
  rintro ⟨⟨G, h⟩, ⟨K, m, k, s, s0, t, low⟩⟩
  have least (P : ℕ → Prop) (i : ℕ) (hi : P i) : ∃ j, IsLeast {x | P x} j := by
    have e : ∃ x, P x := ⟨i, hi⟩
    exact ⟨Nat.find e, Nat.find_spec e, fun _ hx => Nat.find_min' e hx⟩
  have unb : ∃ g : ℕ, ∀ B : ℕ, ∃ u, Realized g u ∧ B < u := by
    by_contra! bounded
    choose b hb using bounded
    obtain ⟨L, d, r, l, a, hd, c, hc⟩ := h ((Finset.range (G + 1)).sup b)
    obtain ⟨g, hg⟩ := least (Spans L) d a
    obtain ⟨u, hu⟩ := least (UnknotsIn L) r c
    have hgd : g ≤ d := hg.2 a
    exact hc u (le_trans (hb g u ⟨L, l, hg, hu⟩)
      (Finset.le_sup (f := b) (Finset.mem_range.mpr (by omega)))) hu.1
  obtain ⟨g, hg⟩ := unb
  refine ⟨⟨g, hg⟩, ?_, fun B => ⟨g, hg (2 * g + B)⟩⟩
  obtain ⟨u, hu⟩ := least (UnknotsIn K) m t
  refine ⟨u, ⟨K, k, ⟨s, ?_⟩, hu⟩, lt_of_not_ge fun hle => low u hle hu.1⟩
  intro d hd
  exact Nat.one_le_iff_ne_zero.mpr fun e => s0 (e ▸ (show Spans K d from hd))
