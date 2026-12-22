import OMAStatements.S_mo_16125

-- ID: mo-16125
-- UTC: 2026-12-22T14:55:03Z
-- Source: 32b49e0662a8b66fa8da33f0f79f069e72e30036
-- Upstream: 9d3f57b180a17252f6e12b91fd08522cb12fa8dc
-- Model: GPT-6

open OMA.S_mo_16125

theorem OMA.solution : type_of% @OMA.S_mo_16125.main := by
  intro s hs w _ bins n entropy
  have hn : 0 < n := by
    unfold n
    exact_mod_cast Finset.card_pos.mpr hs
  have one : ∀ k ∈ bins, 1 ≤ count s w k := by
    intro k hk
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
    unfold count
    exact_mod_cast Finset.card_pos.mpr
      (show (s.filter (fun y => bin w y = bin w x)).Nonempty from
        ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩)
  have total : ∑ k ∈ bins, count s w k = n := by
    unfold count bins n
    exact_mod_cast (Finset.card_eq_sum_card_image (bin w) s).symm
  have eqn : entropy = Real.log n -
      (∑ k ∈ bins, count s w k * Real.log (count s w k)) / n := by
    unfold entropy
    have expand : ∀ k ∈ bins, count s w k / n * Real.log (count s w k / n) =
        (count s w k * Real.log (count s w k) - count s w k * Real.log n) / n := by
      intro k hk
      rw [Real.log_div (zero_lt_one.trans_le (one k hk)).ne' hn.ne']
      ring
    rw [Finset.sum_congr rfl expand, ← Finset.sum_div, Finset.sum_sub_distrib,
      ← Finset.sum_mul, total]
    field_simp
    <;> ring
  refine ⟨eqn, ?_, ?_⟩
  · unfold entropy
    apply neg_nonneg.mpr
    apply Finset.sum_nonpos
    intro k hk
    have bound : count s w k ≤ n := by
      unfold count n
      exact_mod_cast Finset.card_filter_le s (fun x => bin w x = k)
    have hp := div_nonneg (zero_le_one.trans (one k hk)) hn.le
    exact mul_nonpos_of_nonneg_of_nonpos hp
      (Real.log_nonpos hp ((div_le_one hn).mpr bound))
  · rw [eqn]
    exact sub_le_self _ (div_nonneg (Finset.sum_nonneg fun k hk =>
      mul_nonneg (zero_le_one.trans (one k hk)) (Real.log_nonneg (one k hk))) hn.le)
