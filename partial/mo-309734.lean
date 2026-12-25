import OMAStatements.S_mo_309734
import Mathlib

-- ID: mo-309734
-- UTC: 2026-12-25T20:13:16Z
-- SHA: b7f874261d4c155a7c011f64097ceeec69518f09
-- Model: unknown
-- Still needed: construct the triangulation with locally diffeomorphic simplex extensions.
open scoped Manifold ContDiff
open Topology Set TopologicalSpace OMA.S_mo_309734

theorem OMA.partial_1 {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : IsCompact s)
    (f : EuclideanSpace ℝ (Fin n) → M) (hi : InjOn f s)
    (hl : ∀ x ∈ s, IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ f x) :
    ∃ (U : Opens (EuclideanSpace ℝ (Fin n))) (V : Opens M)
      (_ : s ⊆ (U : Set _)) (d : U ≃ₘ⟮𝓡 n, 𝓡 n⟯ V), ∀ x : U, (d x).val = f x := by
  classical
  obtain ⟨t, ht, hit⟩ := hi.exists_mem_nhdsSet hs
    (fun x hx => (hl x hx).contMDiffAt.continuousAt) (by
      intro x hx
      obtain ⟨p,hp,he⟩ := hl x hx
      exact ⟨p.source, p.open_source.mem_nhds hp, fun a ha b hb h =>
        p.toPartialEquiv.injOn ha hb ((he ha).symm.trans (h.trans (he hb)))⟩)
  let L := {x | IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ f x}
  have hL : L ∈ 𝓝ˢ s := by
    apply mem_nhdsSet_iff_forall.mpr
    intro x hx
    obtain ⟨p,hp,he⟩ := hl x hx
    exact Filter.mem_of_superset (p.open_source.mem_nhds hp) fun y hy => ⟨p,hy,he⟩
  obtain ⟨u,hu,hsu,hu'⟩ := mem_nhdsSet_iff_exists.mp (Filter.inter_mem ht hL)
  have inj := hit.mono (show u ⊆ t from fun _ h => (hu' h).1)
  have loc : ∀ x ∈ u, IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ f x :=
    fun _ h => (hu' h).2
  have op : IsOpen (f '' u) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨p,hp,he⟩ := loc x hx
    rw [he hp]
    have ho := p.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (hu.inter p.open_source) inter_subset_right
    exact Filter.mem_of_superset (ho.mem_nhds (mem_image_of_mem _ ⟨hx,hp⟩))
      (by rintro _ ⟨a,ha,rfl⟩; exact ⟨a,ha.1,he ha.2⟩)
  let U : Opens _ := ⟨u,hu⟩
  let V : Opens M := ⟨f '' u,op⟩
  let e : U ≃ V := Equiv.ofBijective (fun x => ⟨f x, x.val, x.property, rfl⟩)
    ⟨fun x y h => Subtype.ext (inj x.property y.property (congrArg Subtype.val h)),
      by rintro ⟨_,x,hx,rfl⟩; exact ⟨⟨x,hx⟩,rfl⟩⟩
  refine ⟨U,V,hsu, { toEquiv := e, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }, fun _ => rfl⟩
  · apply (ContMDiff.subtypeVal_comp_iff V e).mp
    exact fun x => (loc x x.property).contMDiffAt.comp x (contMDiff_subtype_val x)
  · apply (ContMDiff.subtypeVal_comp_iff U e.symm).mp
    intro y
    let x := e.symm y
    have hxy : f x = y.val := congrArg Subtype.val (e.apply_symm_apply y)
    obtain ⟨p,hp,he⟩ := loc x x.property
    have hy : y.val ∈ p.target := by rw [← hxy, he hp]; exact p.map_source hp
    have hd := p.symm.contMDiffOn_toFun.contMDiffAt (p.open_target.mem_nhds hy)
    apply (hd.comp y (contMDiff_subtype_val (U := V) y)).congr_of_eventuallyEq
    have hc : ContinuousAt (p.symm ∘ (Subtype.val : V → M)) y :=
      hd.continuousAt.comp continuous_subtype_val.continuousAt
    have hx : (p.symm ∘ (Subtype.val : V → M)) y ∈ u := by
      change p.symm y.val ∈ u
      rw [← hxy, he hp]
      have eq : p.symm (p x) = x.val := p.left_inv hp
      rw [eq]
      exact x.property
    filter_upwards [hc (hu.mem_nhds hx), continuous_subtype_val.continuousAt
      (p.open_target.mem_nhds hy)] with z hz hz'
    exact inj (e.symm z).property hz ((congrArg Subtype.val (e.apply_symm_apply z)).trans
      ((he (p.map_target hz')).trans (p.right_inv hz')).symm)

theorem OMA.partial_2 {n k : ℕ} (hk : k ≤ n) :
    IsCompact (stdSimplexInRn n k) ∧ Function.Bijective (toStdSimplex hk) := by
  let g : stdSimplex ℝ (Fin (k+1)) → EuclideanSpace ℝ (Fin n) :=
    fun w => WithLp.toLp 2 fun i => if h : i.val < k then w.val (Fin.succ ⟨i.val,h⟩) else 0
  have gc : Continuous g := by
    unfold g
    apply (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp (f := fun w : stdSimplex ℝ (Fin (k+1)) => fun i : Fin n => if h : i.val < k then w.val (Fin.succ ⟨i.val,h⟩) else 0)
    apply continuous_pi
    intro i
    by_cases h : i.val < k
    · simp only [dif_pos h]
      exact (continuous_apply _).comp continuous_subtype_val
    · simp [h]
      exact continuous_const
  have gs (w : stdSimplex ℝ (Fin (k+1))) : w.val 0 + ∑ i, g w i = 1 := by
    have H := w.property.2
    rw [Fin.sum_univ_succ] at H
    rw [← H]
    congr 1
    symm
    calc
      ∑ i : Fin k, w.val i.succ = ∑ i : Fin k, g w (Fin.castLE hk i) := by
        apply Finset.sum_congr rfl
        intro i _
        simp [g,i.isLt]
      _ = ∑ i, g w i := by
        rw [← Finset.sum_image (f := fun i : Fin n => g w i) (g := Fin.castLE hk)
          (fun _ _ _ _ h => Fin.ext (congrArg (fun i : Fin n => i.val) h))]
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
        have h : ¬ i.val < k := fun h => hi (Finset.mem_image.mpr
          ⟨⟨i.val,h⟩,Finset.mem_univ _,Fin.ext rfl⟩)
        simp [g,h]
  have gm (w : stdSimplex ℝ (Fin (k+1))) : g w ∈ stdSimplexInRn n k := by
    refine ⟨fun i => ?_, fun i hi => ?_, ?_⟩
    · by_cases hi : i.val < k
      · simpa [g,hi] using w.property.1 (Fin.succ ⟨i.val,hi⟩)
      · simp [g,hi]
    · simp [g,not_lt.mpr hi]
    · linarith [gs w,w.property.1 0]
  have gl (x : stdSimplexInRn n k) : g (toStdSimplex hk x) = x.val := by
    ext i
    by_cases hi : i.val < k
    · simp only [g,dif_pos hi,toStdSimplex,Fin.cons_succ]
      rfl
    · simp [g,hi,x.property.2.1 i (le_of_not_gt hi)]
  refine ⟨?_,fun a b h => Subtype.ext ((gl a).symm.trans ((congrArg g h).trans (gl b))),?_⟩
  · have eq : stdSimplexInRn n k = range g :=
      Set.ext fun x => ⟨fun hx => ⟨_,gl ⟨x,hx⟩⟩,by rintro ⟨w,rfl⟩; exact gm w⟩
    rw [eq]
    exact isCompact_range gc
  · intro w
    refine ⟨⟨g w,gm w⟩,Subtype.ext (funext fun i => ?_)⟩
    cases i using Fin.cases with
    | zero => simp [toStdSimplex]; linarith [gs w]
    | succ j => simp [toStdSimplex,g]

theorem OMA.partial_3 {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {V : Type} (K : AbstractSimplicialComplex V) (h : Realization K ≃ₜ M)
    (dim : ∀ σ ∈ K.faces, σ.card ≤ n+1)
    (extn : ∀ (σ : Finset V) (hs : σ ∈ K.faces) (k : ℕ) (hk : k ≤ n)
      (e : Fin (k+1) ≃ σ), ∃ f : EuclideanSpace ℝ (Fin n) → M,
        (∀ x : stdSimplexInRn n k, f x = h (simplexMap K σ hs hk e x)) ∧
        ∀ x ∈ stdSimplexInRn n k, IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ f x) :
    Nonempty (NonCuspyTriangulation K n M) := by
  classical
  refine ⟨⟨h,dim,?_⟩⟩
  intro σ hs k hk e
  obtain ⟨f,hf,hl⟩ := extn σ hs k hk e
  obtain ⟨hc,hi,ho⟩ := OMA.partial_2 hk
  have inj : InjOn f (stdSimplexInRn n k) := by
    intro x hx y hy he
    have H := h.injective (((hf ⟨x,hx⟩).symm.trans he).trans (hf ⟨y,hy⟩))
    suffices (⟨x,hx⟩ : stdSimplexInRn n k) = ⟨y,hy⟩ from congrArg Subtype.val this
    apply hi
    apply Subtype.ext
    funext j
    have eq := congrArg (fun z => z.coords (e j).val) H
    simpa [simplexMap,faceMap,Finsupp.onFinset_apply,(e j).property,equivStdSimplex] using eq
  obtain ⟨U,W,hU,d,hd⟩ := OMA.partial_1 hc f inj hl
  refine ⟨U,W,hU,d,?_,fun x => (hd ⟨x.val,hU x.property⟩).trans (hf x)⟩
  rintro _ ⟨_,⟨w,rfl⟩,rfl⟩
  let v : stdSimplex ℝ (Fin (k+1)) := ⟨fun i => w.val (e i),
    fun i => w.property.1 (e i), (Equiv.sum_comp e w.val).trans w.property.2⟩
  obtain ⟨x,hx⟩ := ho v
  have hw : equivStdSimplex e (toStdSimplex hk x) = w := by
    rw [hx]
    exact Subtype.ext (funext fun j => by simp [equivStdSimplex,v])
  have eq := (hd ⟨x.val,hU x.property⟩).trans (hf x)
  unfold simplexMap at eq
  rw [hw] at eq
  exact eq ▸ (d ⟨x.val,hU x.property⟩).property

