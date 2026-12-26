import OMAStatements.S_arxiv_2409_19103
import Mathlib
-- ID: arxiv-2409.19103
-- UTC: 2026-12-26T12:29:35Z
-- SHA: d9793753a4f8928ad975f276ed11c9f43367b658
-- Model: GPT-6
-- Dense domains with infinity outside the source and with continuous extensions in both directions.
-- General domains require controlling disk components and boundary extension.
open scoped OnePoint
open OMA.S_arxiv_2409_19103 Set Filter Topology
theorem OMA.partial_1 {U V : Set Sphere} {f g F G : Sphere → Sphere}
    (fin : ∞ ∉ U) (hu : IsCircleDomain U) (du : Dense U) (dv : Dense V)
    (hr : IsConformallyRemovable (frontier U))
    (hf : IsConformalOn f U) (mf : MapsTo f U V) (mg : MapsTo g V U)
    (l : ∀ x ∈ U, g (f x) = x) (r : ∀ y ∈ V, f (g y) = y)
    (cf : Continuous F) (cg : Continuous G) (ef : EqOn F f U) (eg : EqOn G g V) :
    ∃ M : Mobius, ∀ p ∈ U, f p = M • p := by
  have a : G ∘ F = id := du.denseRange_val.equalizer (cg.comp cf) continuous_id (by
    funext ⟨x, hx⟩
    change G (F x) = x
    rw [ef hx, eg (mf hx), l x hx])
  have b : F ∘ G = id := dv.denseRange_val.equalizer (cf.comp cg) continuous_id (by
    funext ⟨y, hy⟩
    change F (G y) = y
    rw [eg hy, ef (mg hy), r y hy])
  let H : Sphere ≃ₜ Sphere := ⟨⟨F, G, congrFun a, congrFun b⟩, cf, cg⟩
  have h : IsConformalOn H (frontier U)ᶜ := by
    intro p hp
    have pu : p ∈ U := by
      simpa [frontier, du.closure_eq, hu.1.interior_eq] using hp
    obtain ⟨_, d, hd, de⟩ := hf p pu
    refine ⟨cf.continuousAt, d, hd, ?_⟩
    change HasDerivAt (fun z => chart (F p) (F (chartSymm p z))) d _
    rw [ef pu]
    apply de.congr_of_eventuallyEq
    have t : Tendsto (chartSymm p) (𝓝 (chart p p)) (𝓝 p) := by
      by_cases e : p = ∞
      · exact (fin (e ▸ pu)).elim
      · cases p using OnePoint.rec with
        | infty => contradiction
        | coe x =>
          simp only [chart, if_neg e, finiteCoord]
          unfold chartSymm
          simp only [if_neg e]
          exact OnePoint.continuous_coe.continuousAt
    filter_upwards [t (hu.1.mem_nhds pu)] with z hz
    simp only [ef hz]
  obtain ⟨M, hm⟩ := hr.2 H h
  exact ⟨M, fun p hp => (ef hp).symm.trans (hm p)⟩
#print axioms OMA.partial_1
