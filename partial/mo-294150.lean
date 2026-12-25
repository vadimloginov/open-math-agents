import OMAStatements.S_mo_294150
-- ID: mo-294150
-- UTC: 2026-12-25T21:53:38Z
-- SHA: 3d7c5de484fae44671b5c0e1d8278b9726e6f95e
-- Model: GPT-6
-- Continuous distance coordinates with small fibers. A projection to Y
-- and local trivializations are still needed.
open GromovHausdorff Set Metric Filter Topology

theorem OMA.partial_1 (Y : Type) [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (X : ℕ → Type) [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, Nonempty (X i)]
    (h : Tendsto (fun i => ghDist (X i) Y) atTop (𝓝 0)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, ∃ F : X i → Y → ℝ, Continuous F ∧
      (∀ x, ∃ y : Y, ∀ z, |F x z - dist y z| < ε) ∧
      (∀ y : Y, ∃ x, ∀ z, |F x z - dist y z| < ε) ∧
      ∀ x w, F x = F w → dist x w < 2 * ε := by
  filter_upwards [h.eventually (gt_mem_nhds he)] with i hi
  obtain ⟨f,g,hf,hg,e⟩ := ghDist_eq_hausdorffDist (X i) Y
  have hd : hausdorffDist (range f) (range g) < ε := e ▸ (show ghDist (X i) Y < ε from hi)
  have fin := hausdorffEDist_ne_top_of_nonempty_of_bounded (range_nonempty f)
    (range_nonempty g) (isCompact_range hf.continuous).isBounded
    (isCompact_range hg.continuous).isBounded
  have near (x : X i) : ∃ y, dist (f x) (g y) < ε := by
    obtain ⟨_, ⟨y,rfl⟩,hy⟩ := exists_dist_lt_of_hausdorffDist_lt (mem_range_self x) hd fin
    exact ⟨y,hy⟩
  refine ⟨fun x z => dist (f x) (g z), continuous_pi fun z =>
    hf.continuous.dist continuous_const, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨y,hy⟩ := near x
    exact ⟨y, fun z => by rw [← hg.dist_eq y z]; exact lt_of_le_of_lt (abs_dist_sub_le _ _ _) hy⟩
  · intro y
    obtain ⟨_, ⟨x,rfl⟩,hx⟩ := exists_dist_lt_of_hausdorffDist_lt' (mem_range_self y) hd fin
    exact ⟨x, fun z => by rw [← hg.dist_eq y z]; exact lt_of_le_of_lt (abs_dist_sub_le _ _ _) hx⟩
  · intro x w hw
    obtain ⟨y,hy⟩ := near x
    have eq : dist (f x) (g y) = dist (f w) (g y) := congrFun hw y
    rw [← hf.dist_eq x w]
    linarith [dist_triangle_right (f x) (f w) (g y)]
#print axioms OMA.partial_1
