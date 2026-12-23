import OMAStatements.S_mo_377047
import Mathlib
-- ID: mo-377047
-- Model: unknown
-- SHA: 4959691301938946abdfd641e4f0c7ec5c9c71cb
-- UTC: 2026-12-23T17:21:23Z
-- It remains to prove stability of the slice rank condition at incidences
-- and density by smooth vertical perturbations on compact chart patches.
open OMA.S_mo_377047 Manifold Filter Set
open scoped ContDiff Manifold Topology
variable {dM dN c : ℕ} {B M N : Type}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (Euc dM) M] [IsManifold (𝓡 dM) ∞ M]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace (Euc dN) N] [IsManifold (𝓡 dN) ∞ N]
    {p : M → B} {q : N → B}

theorem OMA.partial_1 :
    letI := weakCInfTopology dM dN B M N p q
    Continuous (fun z : BundleMaps dM dN B M N p q × M => z.1.val z.2) := by
  letI := weakCInfTopology dM dN B M N p q
  rw [continuous_def]
  intro s hs
  rw [isOpen_iff_mem_nhds]
  rintro ⟨f,x⟩ hx
  change f.val x ∈ s at hx
  let e := chartAt (Euc dM) x
  let a := chartAt (Euc dN) (f.val x)
  let b := a.restr s
  have hb : b ∈ StructureGroupoid.maximalAtlas N (contDiffGroupoid ∞ (𝓡 dN)) :=
    restr_mem_maximalAtlas _ (StructureGroupoid.chart_mem_maximalAtlas _ _) hs
  have hbx : f.val x ∈ b.source :=
    ⟨mem_chart_source _ _, hs.interior_eq.symm ▸ hx⟩
  have he : x ∈ e.source := mem_chart_source _ _
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Euc dM) M
  obtain ⟨K,hK,hxK,hsub⟩ := exists_compact_subset
    (e.open_source.inter (b.open_source.preimage f.property.1.continuous)) ⟨he,hbx⟩
  have hsrc : K ⊆ e.source := fun _ h => (hsub h).1
  have ht : ∀ u ∈ e '' K, f.val (e.symm u) ∈ b.source := by
    rintro _ ⟨y,hy,rfl⟩
    rw [e.left_inv (hsrc hy)]
    exact (hsub hy).2
  let U := weakBasicSet dM dN B M N p q f 0 e b (e '' K) 1
  have ho : IsOpen U := by
    apply TopologicalSpace.GenerateOpen.basic
    exact ⟨f,0,e,b,e '' K,1, StructureGroupoid.chart_mem_maximalAtlas _ _, hb,
      hK.image_of_continuousOn (e.continuousOn.mono hsrc),
      fun _ ⟨_,hy,heq⟩ => heq ▸ e.map_source (hsrc hy), ht, one_pos, rfl⟩
  have hf : f ∈ U := ⟨ht, by intros; simp⟩
  rw [nhds_prod_eq]
  apply Filter.mem_of_superset (Filter.prod_mem_prod (ho.mem_nhds hf) (mem_interior_iff_mem_nhds.mp hxK))
  rintro ⟨g,y⟩ ⟨hg,hy⟩
  have h := hg.1 (e y) ⟨y,hy,rfl⟩
  rw [e.left_inv (hsrc hy)] at h
  exact (interior_subset (s := s) h.2 : g.val y ∈ s)

theorem OMA.partial_2 (A : Set N) (hA : IsClosed A) :
    letI := weakCInfTopology dM dN B M N p q
    let F := BundleMaps dM dN B M N p q
    let G : Set (F × M) := {z | ∀ x : M, x = z.2 → z.1.val x ∈ A →
    ∃ (W : Set N) (W' : Set (Euc dN)) (Φ : N → Euc dN) (Ψ : Euc dN → N),
      IsOpen W ∧ z.1.val x ∈ W ∧ IsOpen W' ∧
      ContMDiffOn (𝓡 dN) (𝓡 dN) ∞ Φ W ∧
      ContMDiffOn (𝓡 dN) (𝓡 dN) ∞ Ψ W' ∧
      (∀ z ∈ W, Φ z ∈ W' ∧ Ψ (Φ z) = z) ∧
      (∀ w ∈ W', Ψ w ∈ W ∧ Φ (Ψ w) = w) ∧
      Φ '' (A ∩ W) = {w : Euc dN | w ∈ W' ∧ ∀ j : Fin dN, j.val < c → w j = 0} ∧
      ∀ w : Euc dN, ∃ v : Euc dM, ∀ j : Fin dN, j.val < c →
        fderiv ℝ (Φ ∘ z.1.val ∘ (extChartAt (𝓡 dM) x).symm) (extChartAt (𝓡 dM) x x) v j = w j}
    (∀ z ∈ G, z.1.val z.2 ∈ A → G ∈ 𝓝 z) →
    (∀ x : M, ∃ K ∈ 𝓝 x, IsCompact K ∧ Dense {f : F | ∀ y ∈ K, (f,y) ∈ G}) →
    ∃ S : ℕ → Set F, (∀ k, IsOpen (S k) ∧ Dense (S k)) ∧
      (⋂ k, S k) ⊆ {f | IsTransverseTo dM dN c M N f.val A} := by
  letI := weakCInfTopology dM dN B M N p q
  intro F G hstab hd
  have hG : IsOpen G := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    by_cases h : z.1.val z.2 ∈ A
    · exact hstab z hz h
    · have he := OMA.partial_1 (dM := dM) (dN := dN) (p := p) (q := q)
      apply Filter.mem_of_superset ((hA.isOpen_compl.preimage he).mem_nhds (x := z) h)
      intro w hw x hx ha
      subst x
      exact False.elim (hw ha)
  choose K hn hc hdense using hd
  let U := fun x => {f : F | ∀ y ∈ K x, (f,y) ∈ G}
  have ho : ∀ x, IsOpen (U x) := by
    intro x
    rw [isOpen_iff_mem_nhds]
    intro f hf
    obtain ⟨u,v,hu,_,hs,ht,huv⟩ := generalized_tube_lemma
      (isCompact_singleton (x := f)) (hc x) hG (by
        rintro ⟨g,y⟩ ⟨hg,hy⟩
        change g = f at hg
        subst g
        exact hf y hy)
    exact Filter.mem_of_superset (hu.mem_nhds (hs (mem_singleton f)))
      (fun g hg y hy => huv (show (g,y) ∈ u ×ˢ v from ⟨hg,ht hy⟩))
  obtain ⟨t,ht,htc⟩ := TopologicalSpace.countable_cover_nhds hn
  by_cases h : t.Nonempty
  · obtain ⟨a,rfl⟩ := ht.exists_eq_range h
    refine ⟨fun i => U (a i), fun i => ⟨ho _,hdense _⟩, ?_⟩
    intro f hf x hx
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (show x ∈ ⋃ y ∈ range a, K y by rw [htc]; trivial)
    obtain ⟨i,rfl⟩ := hy
    exact (mem_iInter.mp hf i x hxy) x rfl hx
  · refine ⟨fun _ => univ, fun _ => ⟨isOpen_univ,dense_univ⟩, ?_⟩
    intro f _ x _
    obtain ⟨y,hy,_⟩ := mem_iUnion₂.mp (show x ∈ ⋃ y ∈ t, K y by rw [htc]; trivial)
    exact (h ⟨y,hy⟩).elim
