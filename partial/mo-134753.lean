import OMAStatements.S_mo_134753
import Mathlib
-- ID: mo-134753
-- UTC: 2026-12-26T11:51:31Z
-- SHA: daf3ad60a775f656d20559ceb9e5ea645ac7224f
-- Model: GPT-6
-- It remains to bound the guard budget for finite target sets by a
-- universal multiple of the independent witness number.
open OMA.S_mo_134753 Set

theorem OMA.partial_1 {n : ℕ} (v : Fin n → ℂ) : IsCompact (region v) := by
  have hb : IsCompact (boundary v) :=
    isCompact_iUnion fun i => by
      unfold edge
      rw [segment_eq_image]
      exact isCompact_Icc.image (by fun_prop)
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨?_, ?_⟩
  · apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have h : x ∈ (boundary v)ᶜ := fun h => hx (Or.inl h)
    filter_upwards [connectedComponentIn_mem_nhds (hb.isClosed.isOpen_compl.mem_nhds h)]
      with y hy
    rintro (hyb | ⟨_, hyc⟩)
    · exact connectedComponentIn_subset _ _ hy hyb
    · exact hx (Or.inr ⟨h, by rwa [connectedComponentIn_eq hy]⟩)
  · obtain ⟨R, hR⟩ := hb.isBounded.exists_norm_le
    refine isBounded_iff_forall_norm_le.mpr ⟨max R 0, ?_⟩
    intro x hx
    by_contra! h
    have hx0 : 0 < ‖x‖ := lt_of_le_of_lt (le_max_right _ _) h
    have hr : R < ‖x‖ := lt_of_le_of_lt (le_max_left _ _) h
    rcases hx with hx | ⟨_, hc⟩
    · exact hr.not_ge (hR x hx)
    let f := fun t : ℝ => t • x
    have hi : f '' Ici 1 ⊆ connectedComponentIn (boundary v)ᶜ x := by
      refine (isPreconnected_Ici.image f (by unfold f; fun_prop)).subset_connectedComponentIn
        ⟨1, by simp, one_smul ℝ x⟩ ?_
      rintro _ ⟨t, ht, rfl⟩ ht'
      have hl := hR _ ht'
      unfold f at hl
      change 1 ≤ t at ht
      rw [norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ t)] at hl
      nlinarith
    obtain ⟨B,hB⟩ := hc.exists_norm_le
    obtain ⟨t,ht⟩ := exists_gt (max 1 (B / ‖x‖))
    have ht1 := (le_max_left _ _).trans ht.le
    have hl := hB _ (hi ⟨t, ht1, rfl⟩)
    unfold f at hl
    rw [norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ t)] at hl
    exact (div_lt_iff₀ hx0 |>.mp ((le_max_right _ _).trans_lt ht)).not_ge hl

theorem OMA.partial_2 {n k : ℕ} (v : Fin n → ℂ)
    (h : ∀ F : Finset (region v), ∃ g : Fin k → ℂ,
      (∀ i, g i ∈ region v) ∧ ∀ x ∈ F, ∃ i, Sees v (g i) x) :
    ∃ S, IsGuardSet v S ∧ S.card ≤ k := by
  classical
  have hc := OMA.partial_1 v
  let K : Set (Fin k → ℂ) := univ.pi (fun _ => region v)
  have hk : IsCompact K := isCompact_univ_pi fun _ => hc
  let T := fun x : region v => {g : Fin k → ℂ | ∃ i, Sees v (g i) x}
  have ht : ∀ x, IsClosed (T x) := by
    intro x
    have he : T x = ⋃ i : Fin k, ⋂ t : Icc (0 : ℝ) 1,
        {g : Fin k → ℂ | (1 - t.val) • g i + t.val • x.val ∈ region v} := by
      ext g
      simp only [T, mem_ofPred_eq, mem_iUnion, mem_iInter, Sees, segment_eq_image,
        subset_def, forall_mem_image, Subtype.forall]
    rw [he]
    exact isClosed_iUnion_of_finite fun i => isClosed_iInter fun t =>
      hc.isClosed.preimage (show Continuous (fun g : Fin k → ℂ =>
        (1 - t.val) • g i + t.val • x.val) by fun_prop)
  have hf : ∀ F : Finset (region v), (K ∩ ⋂ x ∈ F, T x).Nonempty := by
    intro F
    obtain ⟨g, hg, hg'⟩ := h F
    exact ⟨g, fun i _ => hg i, mem_iInter₂.mpr hg'⟩
  obtain ⟨g, hg, hg'⟩ := hk.inter_iInter_nonempty T ht hf
  refine ⟨Finset.univ.image g, ⟨?_, ?_⟩, Finset.card_image_le.trans (by simp)⟩
  · intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact hg i trivial
  · intro y hy
    obtain ⟨i, hi⟩ := mem_iInter.mp hg' ⟨y, hy⟩
    exact ⟨g i, Finset.mem_image_of_mem _ (Finset.mem_univ _), hi⟩

theorem OMA.partial_3 {n : ℕ} (v : Fin n → ℂ) : ∃ S, IsGuardSet v S := by
  classical
  let U := fun x : region v => interior {y | y ∈ region v → Sees v x y}
  have cover : region v ⊆ ⋃ x, U x := by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨x,hx⟩, mem_interior_iff_mem_nhds.mpr ?_⟩
    let B := ⋃ i : {i // x ∉ edge v i}, edge v i.val
    have hc : IsClosed B := by
      apply isClosed_iUnion_of_finite
      intro i
      unfold edge
      rw [segment_eq_image]
      exact (isCompact_Icc.image (by fun_prop)).isClosed
    have hxb : x ∈ Bᶜ := by
      intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact i.property hi
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hc.isOpen_compl.mem_nhds hxb)
    refine Filter.mem_of_superset (Metric.ball_mem_nhds x hr) ?_
    intro y hy hyr z hz
    change z ∈ segment ℝ x y at hz
    by_cases h : segment ℝ z y ⊆ (boundary v)ᶜ
    · have hzy := (convex_segment (𝕜 := ℝ) z y).isPreconnected.subset_connectedComponentIn
        (right_mem_segment ℝ z y) h (left_mem_segment ℝ z y)
      rcases hyr with h' | ⟨_, hb⟩
      · exact (h (right_mem_segment ℝ z y) h').elim
      exact Or.inr ⟨h (left_mem_segment ℝ z y), by rwa [← connectedComponentIn_eq hzy]⟩
    obtain ⟨w, hw, hw'⟩ := Set.not_subset.mp h
    obtain ⟨i, hi⟩ := mem_iUnion.mp (not_not.mp hw' : w ∈ boundary v)
    have hz' := mem_segment_iff_wbtw.mp hz
    have hw'' := mem_segment_iff_wbtw.mp hw
    have hxi : x ∈ edge v i := by
      by_contra hn
      have hwball := (convex_ball x r).segment_subset (Metric.mem_ball_self hr) hy
        (hz'.trans_right hw'').mem_segment
      exact hball hwball (mem_iUnion.mpr ⟨⟨i, hn⟩, hi⟩)
    exact Or.inl (mem_iUnion.mpr ⟨i, (convex_segment (𝕜 := ℝ) _ _).segment_subset hxi hi
      (hz'.trans_right_left hw'').mem_segment⟩)
  obtain ⟨F,hF⟩ := (OMA.partial_1 v).elim_finite_subcover U (fun _ => isOpen_interior) cover
  refine ⟨F.image Subtype.val, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    exact x.property
  · intro y hy
    obtain ⟨x,hx,hxy⟩ := mem_iUnion₂.mp (hF hy)
    exact ⟨x, Finset.mem_image_of_mem _ hx, interior_subset hxy hy⟩

theorem OMA.partial_4 {n C : ℕ} (v : Fin n → ℂ)
    (x₀ : region v) (h : ∀ F : Finset (region v), ∃ W, IsWitnessSet v W ∧
      ∃ g : Fin (C * W.card) → ℂ, (∀ i, g i ∈ region v) ∧ ∀ x ∈ F, ∃ i, Sees v (g i) x) :
    ∃ S W, IsGuardSet v S ∧ IsWitnessSet v W ∧ S.card ≤ C * W.card := by
  classical
  obtain ⟨A,hA⟩ := OMA.partial_3 v
  by_contra hn
  have bound : ∀ W, IsWitnessSet v W → C * W.card ≤ A.card := by
    intro W hw
    exact le_of_not_gt fun h' => hn ⟨A,W,hA,hw,h'.le⟩
  let P := fun k => ∃ W, IsWitnessSet v W ∧ C * W.card = k
  let k := Nat.findGreatest P A.card
  obtain ⟨W₀,h₀,_⟩ := h ∅
  have hk : P k := Nat.findGreatest_spec (bound W₀ h₀) ⟨W₀,h₀,rfl⟩
  obtain ⟨W,hw,he⟩ := hk
  suffices ∃ S, IsGuardSet v S ∧ S.card ≤ k by
    obtain ⟨S,hS,hk'⟩ := this
    exact hn ⟨S,W,hS,hw,he.symm ▸ hk'⟩
  apply OMA.partial_2
  intro F
  obtain ⟨U,hu,g,hg,hg'⟩ := h F
  have hl : C * U.card ≤ k := Nat.le_findGreatest (bound U hu) ⟨U,hu,rfl⟩
  refine ⟨fun i => if hi : i.val < C * U.card then g ⟨i.val,hi⟩ else x₀.val, ?_, ?_⟩
  · intro i
    dsimp only
    split
    · exact hg _
    · exact x₀.property
  · intro x hx
    obtain ⟨i,hi⟩ := hg' x hx
    exact ⟨Fin.castLE hl i, by simp only [Fin.val_castLE, dif_pos i.isLt]; exact hi⟩
