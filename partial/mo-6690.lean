import OMAStatements.S_mo_6690
import Mathlib
-- ID: mo-6690
-- UTC: 2026-12-26T18:00:33Z
-- SHA: a70ee3a3972bd546835c11235ba63f2c004c86bd
-- Model: GPT-6

open OMA.S_mo_6690 Set Metric

-- A rigid placement sends the relative interior to an open planar set.
-- Identify a closed disk in the facet with the corresponding planar disk.
-- Its isometric self-map is onto by recurrence of iterates in a compact space.
set_option maxHeartbeats 1600000 in
theorem OMA.partial_1 {P : Set Space} (U : EdgeUnfolding P) (F : Facet P) :
    IsOpen (U.place F '' intrinsicInterior ℝ F.val) := by
  have onto {X : Type} [MetricSpace X] [CompactSpace X] (f : X → X) (hi : Isometry f) :
      Function.Surjective f := by
    intro x
    change x ∈ range f
    rw [← (isCompact_range hi.continuous).isClosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨z, φ, hφ, hz⟩ := CompactSpace.tendsto_subseq (fun i : ℕ => f^[i] x)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hz.cauchySeq ε hε
    have h := hN N le_rfl (N+1) (by omega)
    simp only [Function.comp_apply] at h
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (hφ (Nat.lt_succ_self N))
    have it (i : ℕ) : Isometry (f^[i]) := by
      induction i with
      | zero => exact isometry_id
      | succ i ih => rw [Function.iterate_succ]; exact ih.comp hi
    rw [hk, Nat.add_assoc, Function.iterate_add_apply, (it _).dist_eq,
        Function.iterate_succ_apply'] at h
    exact ⟨_, ⟨_, rfl⟩, h⟩
  apply Metric.isOpen_iff.mpr
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  let L := affineSpan ℝ F.val
  let _ : Nonempty L := ⟨x⟩
  have dim : Module.finrank ℝ L.direction = 2 := by
    rw [show L = affineSpan ℝ F.val from rfl, direction_affineSpan]
    exact F.property.2.2
  let b := (stdOrthonormalBasis ℝ L.direction).reindex (finCongr dim)
  let e : L ≃ᵃⁱ[ℝ] Plane :=
    ((AffineIsometryEquiv.vaddConst ℝ x).symm.trans b.repr.toAffineIsometryEquiv).trans
      (AffineIsometryEquiv.vaddConst ℝ (U.place F x.val))
  have ex : e x = U.place F x.val := by
    simp [e, AffineIsometryEquiv.coe_vaddConst_symm, AffineIsometryEquiv.coe_vaddConst]
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (isOpen_interior.mem_nhds hx)
  let B := closedBall x r
  have inside (y : B) : y.val.val ∈ F.val := by
    exact (interior_subset (hball y.property) : y.val ∈ (Subtype.val ⁻¹' F.val : Set L))
  have back (p : Plane) : dist (e.symm p) x = dist p (U.place F x.val) := by
    rw [← e.dist_map, e.apply_symm_apply, ex]
  let f : B → B := fun y => ⟨e.symm (U.place F y.val.val), by
    apply mem_closedBall.mpr
    rw [back, U.rigid F _ (inside y) _ (interior_subset hx : x ∈ (Subtype.val ⁻¹' F.val : Set L))]
    exact mem_closedBall.mp y.property⟩
  have fi : Isometry f := by
    apply Isometry.of_dist_eq
    intro y z
    change dist (e.symm _) (e.symm _) = _
    rw [e.symm.dist_map, U.rigid F _ (inside y) _ (inside z)]
    rfl
  have _ : ProperSpace L := ProperSpace.of_isClosed L.closed_of_finiteDimensional
  have _ : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall x r)
  refine ⟨r, hr, ?_⟩
  intro p hp
  have hmem : e.symm p ∈ B := mem_closedBall.mpr ((back p).trans_le (mem_ball.mp hp).le)
  obtain ⟨y, hy⟩ := onto f fi ⟨_, hmem⟩
  exact ⟨_, ⟨y.val, hball y.property, rfl⟩, e.symm.injective (congrArg Subtype.val hy)⟩

-- It remains to construct one unfolding passing all tests on a dense set.
-- The same unfolding must work simultaneously at every test point.
theorem OMA.partial_2 {P : Set Space} (U : EdgeUnfolding P) (D : Set Plane) (hd : Dense D)
    (test : ∀ p ∈ D, thickness U p ≤ 2) : ∀ p, thickness U p ≤ 2 := by
  have hopen := OMA.partial_1 U
  intro p
  by_contra! h
  obtain ⟨T, ht, hc⟩ := Set.exists_subset_encard_eq (show 2 + 1 ≤ thickness U p from (ENat.add_one_le_iff (by simp)).mpr h)
  have hf : T.Finite := encard_ne_top_iff.mp (by rw [hc]; simp)
  let A := fun F : Facet P => U.place F '' intrinsicInterior ℝ F.val
  have ho : IsOpen (⋂ F ∈ T, A F) := hf.isOpen_biInter (fun F _ => hopen F)
  obtain ⟨q, hq, hD⟩ := hd.inter_open_nonempty _ ho ⟨p, mem_iInter₂.mpr fun F hF => ht hF⟩
  have hs : T ⊆ {F | q ∈ A F} := fun F hF => mem_iInter₂.mp hq F hF
  have hh := (encard_mono hs).trans (test q hD)
  rw [hc] at hh
  norm_num at hh

