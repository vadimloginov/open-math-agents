import OMAStatements.S_arxiv_2302_12224
import Mathlib
-- ID: arxiv-2302.12224
-- UTC: 2026-12-26T14:25:50Z
-- SHA: 29abac24ba0ec52506c8bb98e843b314a31199da
-- Model: GPT-6
-- The number of infinite components at large beta remains to be proved.
open OMA.S_arxiv_2302_12224 Filter MeasureTheory SimpleGraph
open scoped Topology

set_option maxHeartbeats 1600000 in
theorem OMA.partial_1 {d : ℕ} {β : ℝ} {μ : Measure (Configuration d)}
    [IsProbabilityMeasure μ] (h : IsTorusLimit β μ) :
    ∀ᵐ ω ∂μ, (edgeGraph fun e => ω e = true).IsAcyclic := by
  classical
  obtain ⟨s, hs, hl⟩ := h
  have pos : ∀ᵐ ω ∂μ, ∀ F : Finset (Edge ℤ d), (∀ e ∈ F, ω e = true) →
      (μ {w | ∀ e ∈ F, w e = true}).toReal ≠ 0 := by
    refine ae_all_iff.mpr fun F => ?_
    by_cases hz : (μ {w | ∀ e ∈ F, w e = true}).toReal = 0
    · have h0 := ((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right (measure_ne_top μ _)
      exact (ae_iff.mpr (show μ {w | ¬ (¬ ∀ e ∈ F, w e = true)} = 0 by
        simpa using h0) : ∀ᵐ w ∂μ, ¬ ∀ e ∈ F, w e = true).mono fun _ hw h' => (hw h').elim
    · exact Eventually.of_forall fun _ _ => hz
  filter_upwards [pos] with ω hw
  intro v c hc
  let S := c.support.toFinset
  let F := (S ×ˢ (Finset.univ : Finset (Fin d))).filter fun e => ω e = true
  have hn := hw F fun e he => (Finset.mem_filter.mp he).2
  let f (k : ℕ) (x : ↥S) : Vertex (ZMod (s k + 3)) d := fun i => (x.val i : ZMod (s k + 3))
  have hi : ∀ᶠ k in atTop, Function.Injective (f k) := by
    have hh : ∀ᶠ k in atTop, ∀ x y : ↥S, ∀ i : Fin d, (x.val i - y.val i).natAbs ≤ s k :=
      eventually_all.mpr fun x => eventually_all.mpr fun y => eventually_all.mpr fun i =>
        hs.tendsto_atTop.eventually (eventually_ge_atTop _)
    filter_upwards [hh] with k hk
    intro x y he
    apply Subtype.ext
    funext i
    by_contra hne
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (x.val i - y.val i) (s k + 3)).mp
      (by rw [Int.cast_sub]; exact sub_eq_zero.mpr (congrFun he i))
    have hle := Int.natAbs_le_of_dvd_ne_zero hd (sub_ne_zero.mpr hne)
    have := hk x y i
    omega
  obtain ⟨k, hk, hp⟩ := (hi.and ((hl F).eventually (isOpen_ne.mem_nhds hn))).exists
  apply hp
  apply div_eq_zero_iff.mpr; left
  apply Finset.sum_eq_zero
  intro A _
  split
  next hA =>
    unfold weight
    apply if_neg
    intro ac
    have rel : ∀ x y : ↥S, (∃ i : Fin d, ω (x.val, i) = true ∧ y.val = x.val + Pi.single i 1) →
        ∃ i : Fin d, (f k x, i) ∈ A ∧ f k y = f k x + Pi.single i 1 := by
      rintro x y ⟨i, ho, hy⟩
      refine ⟨i, hA (x.val, i) (by simp [F, x.property, ho]), ?_⟩
      funext j
      simp only [f, hy, Pi.add_apply, Int.cast_add]
      by_cases hj : j = i <;> simp [hj]
    let G := edgeGraph fun e => ω e = true
    let g : G.induce (S : Set _) →g edgeGraph (fun e => e ∈ A) :=
      ⟨f k, by
        intro x y hxy
        simp only [induce_adj, G, edgeGraph, fromRel_adj] at hxy
        rw [edgeGraph, fromRel_adj]
        exact ⟨fun he => hxy.1 (congrArg Subtype.val (hk he)), hxy.2.imp (rel x y) (rel y x)⟩⟩
    have hm : ∀ x ∈ c.support, x ∈ (S : Set _) := by simp [S]
    exact ac.comap g hk (c.induce _ hm)
      (Walk.IsCycle.of_map (f := (Embedding.induce _).toHom) (by rw [Walk.map_induce]; exact hc))
  next => rfl
