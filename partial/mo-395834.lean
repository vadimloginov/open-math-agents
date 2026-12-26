import OMAStatements.S_mo_395834
-- ID: mo-395834
-- UTC: 2026-12-26T09:56:08Z
-- SHA: 83f3fb838a73f4cbf5b61d84ba8a4bde9b502c6c
-- Model: GPT-6
-- Uniform local distance control for all admissible motions.
-- Closure of admissible foldings under maximizing limits remains open.
open OMA.S_mo_395834 Set Filter
open scoped Topology ENNReal

theorem OMA.partial_1 (P : Blank) (x : P.region) :
    ∀ᶠ y : P.region in 𝓝 x, ∀ w : Wrapping P, ∀ t : Time,
      edist (w.motion (t,x)) (w.motion (t,y)) ≤ edist x.val y.val := by
  obtain ⟨n,v,h⟩ := P.polygonal
  have H : ∀ᶠ y : P.region in 𝓝 x, ∀ i, y.val ∈ triangle (v i) → x.val ∈ triangle (v i) := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : x.val ∈ triangle (v i)
    · exact Eventually.of_forall fun _ _ => hi
    have hc : IsClosed (triangle (v i)) := ((finite_range _).isCompact_convexHull ℝ).isClosed
    filter_upwards [continuous_subtype_val.continuousAt (hc.isOpen_compl.mem_nhds hi)] with y hy
    exact fun e => (hy e).elim
  filter_upwards [H] with y hy
  intro w t
  obtain ⟨i,hi⟩ := mem_iUnion.mp (show y.val ∈ ⋃ i, triangle (v i) from h ▸ y.property)
  let L : ℝ → Plane := AffineMap.lineMap x.val y.val
  have hl : LipschitzWith (nndist x.val y.val) L := lipschitzWith_lineMap _ _
  have hs : ∀ u : Time, L u ∈ P.region := by
    intro u
    rw [h]
    exact mem_iUnion.mpr ⟨i, (convex_convexHull ℝ _).segment_subset (hy i hi) hi
      (lineMap_mem_segment ℝ _ _ u.property)⟩
  let γ : C(Time,P.region) := ⟨fun u => ⟨L u, hs u⟩,
    (hl.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have e := eVariationOn.edist_le (fun u => w.motion (t,γ u)) (mem_univ (0 : Time)) (mem_univ 1)
  rw [w.inextensible t γ] at e
  have hv : eVariationOn (fun u : Time => (u : ℝ)) univ = 1 := by
    have hm : MonotoneOn (fun u : Time => (u : ℝ)) univ := fun _ _ _ _ hle => hle
    have hu : Icc (0 : Time) 1 = univ := eq_univ_of_forall fun u => u.property
    simpa [hu] using hm.eVariationOn_eq (mem_univ (0 : Time)) (mem_univ 1)
  have he := e.trans (hl.lipschitzOnWith.comp_eVariationOn_le
    (show MapsTo (fun u : Time => (u : ℝ)) univ univ from mapsTo_univ _ _))
  have a : γ 0 = x := Subtype.ext (by simp [γ,L])
  have b : γ 1 = y := Subtype.ext (by simp [γ,L])
  simpa [a,b,hv] using he

#print axioms OMA.partial_1

theorem OMA.partial_2 (P : Blank) (a : P.region) :
    ∃ R : ℝ≥0∞, R ≠ ⊤ ∧ ∀ x : P.region, ∀ w : Wrapping P, ∀ t : Time,
      edist (w.motion (t,a)) (w.motion (t,x)) ≤ R := by
  obtain ⟨e⟩ := P.disk
  let _ : ConnectedSpace P.region := e.connectedSpace_iff.mpr inferInstance
  let _ : CompactSpace P.region := e.symm.compactSpace
  let B (x : P.region) (R : ℝ≥0∞) := ∀ w : Wrapping P, ∀ t : Time,
      edist (w.motion (t,a)) (w.motion (t,x)) ≤ R
  let S := {x | ∃ R, R ≠ ⊤ ∧ B x R}
  have localB (x : P.region) : ∀ᶠ y : P.region in 𝓝 x,
      ∀ w : Wrapping P, ∀ t : Time, edist (w.motion (t,x)) (w.motion (t,y)) ≤ 1 := by
    filter_upwards [OMA.partial_1 P x, Metric.eball_mem_nhds x zero_lt_one] with y h hy
    intro w t
    exact (h w t).trans (show edist x y ≤ 1 by rw [edist_comm]; exact (Metric.mem_eball.mp hy).le)
  have step (x y : P.region) (R : ℝ≥0∞) (hx : B x R)
      (h : ∀ w : Wrapping P, ∀ t : Time, edist (w.motion (t,x)) (w.motion (t,y)) ≤ 1) :
      B y (R + 1) := fun w t => (edist_triangle _ (w.motion (t,x)) _).trans
        (add_le_add (hx w t) (h w t))
  have hc : IsClopen S := by
    constructor
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.mpr
      intro x hx
      filter_upwards [localB x] with y h
      rintro ⟨R,hR,hy⟩
      exact hx ⟨R+1, by simp [hR], step y x R hy (fun w t => by rw [edist_comm]; exact h w t)⟩
    · apply isOpen_iff_mem_nhds.mpr
      rintro x ⟨R,hR,hx⟩
      filter_upwards [localB x] with y h
      exact ⟨R+1, by simp [hR], step x y R hx h⟩
  have hs := hc.eq_univ ⟨a,0,by simp,fun w t => by simp⟩
  suffices ∃ R, R ≠ ⊤ ∧ ∀ x ∈ (univ : Set P.region), B x R by simpa [B] using this
  refine isCompact_univ.induction_on (p := fun s : Set P.region => ∃ R, R ≠ ⊤ ∧ ∀ x ∈ s, B x R)
    ⟨0,by simp,by simp⟩ ?_ ?_ ?_
  · rintro s t h ⟨R,hR,ht⟩
    exact ⟨R,hR,fun x hx => ht x (h hx)⟩
  · rintro s t ⟨R,hR,h⟩ ⟨T,hT,g⟩
    refine ⟨R+T, by simp [hR,hT], ?_⟩
    rintro x (hx|hx) w t'
    · exact (h x hx w t').trans le_self_add
    · exact (g x hx w t').trans le_add_self
  · intro x _
    obtain ⟨R,hR,hx⟩ := show x ∈ S by rw [hs]; trivial
    rw [nhdsWithin_univ]
    exact ⟨_, localB x, R+1, by simp [hR], fun y h => step x y R hx h⟩
#print axioms OMA.partial_2
