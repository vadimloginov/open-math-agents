import OMAStatements.S_mo_372739
import Mathlib

-- Problem: mo-372739
-- Upstream: https://mathoverflow.net/questions/372739
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_372739
open Set Metric Topology OMA.S_mo_372739

variable {X I : Type} [TopologicalSpace X] [T2Space X]

omit [T2Space X] in
lemma hits (U : I → Set X) (hd : (univ : Set I).PairwiseDisjoint U)
    (hc : ∀ A : Set X, (∀ i, (A ∩ U i).Subsingleton) → IsClosed A)
    (K : Set X) (hk : IsCompact K) :
    {i | (K ∩ U i).Nonempty}.Finite := by
  let S := {i | (K ∩ U i).Nonempty}
  choose f hf using fun i : S => show ∃ x, x ∈ K ∩ U i.val from i.property
  have unique (i : S) (j : I) (h : f i ∈ U j) : i.val = j := by
    by_contra hn
    exact disjoint_left.mp (hd (mem_univ _) (mem_univ _) hn) (hf i).2 h
  have cl (A : Set X) (ha : A ⊆ range f) : IsClosed A := by
    apply hc
    rintro j x hx y hy
    obtain ⟨i, rfl⟩ := ha hx.1
    obtain ⟨k, rfl⟩ := ha hy.1
    exact congrArg f (Subtype.ext ((unique i j hx.2).trans (unique k j hy.2).symm))
  have cp := hk.of_isClosed_subset (cl _ Subset.rfl) (range_subset_iff.mpr fun i => (hf i).1)
  have fin := cp.finite (by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro x hx
    refine ⟨_, (cl (range f \ {x}) sdiff_subset).isOpen_compl, ?_⟩
    ext y
    simp only [mem_inter_iff, mem_compl_iff, mem_sdiff, mem_singleton_iff]
    grind)
  have inj : Function.Injective f := by
    intro i j e
    exact Subtype.ext (unique i j.val (e.symm ▸ (hf j).2))
  let := fin.fintype
  exact finite_coe_iff.mp (Finite.of_injective (Set.rangeFactorization f)
    (fun _ _ h => inj (congrArg Subtype.val h)))

lemma weak (ht : CompactTest X) (U F : I → Set X) (sub : ∀ i, U i ⊆ F i)
    (cov : ∀ x, ∃ i, x ∈ U i)
    (fin : ∀ K : Set X, IsCompact K → {i | (K ∩ U i).Nonempty}.Finite)
    (A : Set X) (ha : ∀ i, (U i).Nonempty → IsClosed (A ∩ F i)) : IsClosed A := by
  apply ht
  intro K hk
  let S := {i | (K ∩ U i).Nonempty}
  have eq : A ∩ K = (⋃ i ∈ S, A ∩ F i) ∩ K := by
    ext x
    constructor
    · rintro ⟨hx, h⟩
      obtain ⟨i, hi⟩ := cov x
      exact ⟨mem_iUnion₂.mpr ⟨i, ⟨x, h, hi⟩, hx, sub i hi⟩, h⟩
    · rintro ⟨h, hx⟩
      obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp h
      exact ⟨hi.1, hx⟩
  rw [eq]
  exact ((fin K hk).isClosed_biUnion (fun i hi => ha i (hi.mono inter_subset_right))).inter hk.isClosed

lemma forward (h : Nonempty (CWComplex (univ : Set X))) : CompactCellDecomposition X := by
  obtain ⟨c⟩ := h
  refine ⟨fun A ha => c.closed' A (subset_univ _) (fun n i =>
    ha _ ((isCompact_closedBall _ _).image_of_continuousOn (c.continuousOn n i))),
    c.cell, c.map, c.source_eq, c.continuousOn, c.continuousOn_symm, c.pairwiseDisjoint',
    CWComplex.iUnion_openCell_eq_complex, ?_, hits _ c.pairwiseDisjoint' ?_⟩
  · intro n i x hx
    obtain ⟨J, hj⟩ := CWComplex.cellFrontier_subset_finite_openCell (C := (univ : Set X)) n i
    obtain ⟨m, hm, hy⟩ := mem_iUnion₂.mp (hj ⟨x, hx, rfl⟩)
    obtain ⟨j, _, hz⟩ := mem_iUnion₂.mp hy
    exact mem_iUnion₂.mpr ⟨m, hm, mem_iUnion.mpr ⟨j, hz⟩⟩
  · intro A ha
    exact CWComplex.isClosed_of_isClosed_inter_openCell_or_isClosed_inter_closedCell
      (subset_univ A) fun n _ j => Or.inl (ha ⟨n,j⟩).finite.isClosed

lemma backward (h : CompactCellDecomposition X) : Nonempty (CWComplex (univ : Set X)) := by
  classical
  obtain ⟨ht, I, f, hs, hc, hi, hd, hu, hb, hf⟩ := h
  let U := fun p : Σ n, I n => f p.1 p.2 '' ball 0 1
  let F := fun p : Σ n, I n => f p.1 p.2 '' closedBall 0 1
  have sub (p) : U p ⊆ F p := image_mono ball_subset_closedBall
  have cov (x : X) : ∃ p, x ∈ U p := by
    obtain ⟨n, i, hx⟩ := mem_iUnion₂.mp (hu.symm ▸ mem_univ x :
      x ∈ ⋃ n, ⋃ i, f n i '' ball 0 1)
    exact ⟨⟨n,i⟩, hx⟩
  refine ⟨⟨I, f, hs, hc, hi, hd, ?_, fun A _ ha =>
    weak ht U F sub cov hf A (fun p _ => ha p.1 p.2), ?_⟩⟩
  · intro n i
    have fin := hf _ ((isCompact_sphere _ _).image_of_continuousOn
      ((hc n i).mono sphere_subset_closedBall))
    have ft (m : ℕ) := fin.preimage (show Function.Injective
      (Sigma.mk m : I m → Σ k, I k) from fun _ _ e => by simpa using e).injOn
    refine ⟨fun m => (ft m).toFinset, ?_⟩
    intro x hx
    obtain ⟨m, hm, hy⟩ := mem_iUnion₂.mp (hb n i hx)
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    exact mem_iUnion₂.mpr ⟨m, hm, mem_iUnion₂.mpr ⟨j,
      (ft m).mem_toFinset.mpr ⟨_, ⟨x, hx, rfl⟩, hj⟩, sub ⟨m,j⟩ hj⟩⟩
  · apply eq_univ_of_forall
    intro x
    obtain ⟨p,hp⟩ := cov x
    exact mem_iUnion₂.mpr ⟨p.1, p.2, sub p hp⟩

lemma tri (ht : CompactTest X) : Triangulable X ↔ CompactTriangulation X := by
  classical
  constructor
  · rintro ⟨V, c, hc⟩
    refine ⟨V, c, ?_⟩
    let s := fun x => (c.coord x).support
    let U := fun t : Finset V => {x | s x = t}
    have hd : (univ : Set (Finset V)).PairwiseDisjoint U := by
      intro i _ j _ hij
      exact disjoint_left.mpr fun x hi hj => hij ((show s x = i from hi).symm.trans hj)
    intro K hk
    refine (hits U hd ?_ K hk).subset ?_
    · intro A ha
      apply hc
      intro x
      have fin : (⋃ t ∈ (s x).powerset, A ∩ U t).Finite :=
        (s x).powerset.finite_toSet.biUnion fun t _ => (ha t).finite
      apply Set.Finite.isClosed
      apply fin.subset
      rintro y ⟨hy, h⟩
      exact mem_iUnion₂.mpr ⟨s y, Finset.mem_powerset.mpr h, hy, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
  · rintro ⟨V, c, hc⟩
    refine ⟨V, c, ?_⟩
    let s := fun x => (c.coord x).support
    let U := fun t : Finset V => {x | s x = t}
    let F := fun t : Finset V => {x | s x ⊆ t}
    intro A ha
    apply weak ht U F (fun t x h => by
      exact (show s x = t from h).subset) (fun x => ⟨s x, rfl⟩) _ A
    · rintro t ⟨x, hx⟩
      change s x = t at hx
      subst t
      exact ha x
    · intro K hk
      apply (hc K hk).subset
      rintro t ⟨x, hx, he⟩
      exact ⟨x, hx, he⟩

end OMA.Aux_mo_372739

open OMA.Aux_mo_372739 in
theorem OMA.solution : type_of% @OMA.S_mo_372739.main := by
  intro X _ _
  refine ⟨⟨forward, backward⟩, ?_⟩
  constructor
  · rintro ⟨h, hn⟩
    exact ⟨forward h, hn ∘ (tri (forward h).1).mpr⟩
  · rintro ⟨h, hn⟩
    exact ⟨backward h, hn ∘ (tri h.1).mp⟩
