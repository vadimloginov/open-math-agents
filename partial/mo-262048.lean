import OMAStatements.S_mo_262048
import Mathlib.Analysis.Convex.Topology
-- mo-262048
-- UTC: 2026-12-25T23:58:01Z
-- SHA: 3a16ea2307bd5a5489530016140d8cbc48e2c17b
-- Model: GPT-6
-- Still needed: contract the reparametrizations and identify the homotopy
-- type of the space of labeled spherical realizations.
open OMA.S_mo_262048

theorem OMA.partial_1 (T : OMA.S_mo_262048.Complex) (h : IsGeodesicTriangulation T) :
    ∃ e : ↥T.space ≃ₜ Sphere2, ∀ x, (e x : E) = ‖(x : E)‖⁻¹ • (x : E) := by
  classical
  have slice (s) (hs : s ∈ T.faces) : ∃ l : E →ₗ[ℝ] ℝ, ∀ x ∈ convexHull ℝ (s : Set E), l x = 1 := by
    have hi : LinearIndepOn ℝ id (s : Set E) := h.independent_vertices s hs
    let b := Module.Basis.extend hi
    let l := b.constr ℝ (fun _ => (1 : ℝ))
    refine ⟨l, ?_⟩
    change convexHull ℝ (s : Set E) ⊆ {x | l x = 1}
    apply convexHull_min
    · intro x hx
      have hh := b.constr_basis ℝ (fun _ => (1 : ℝ)) ⟨x, hi.subset_extend (Set.subset_univ _) hx⟩
      rw [show b _ = x from Module.Basis.extend_apply_self hi ⟨x, hi.subset_extend (Set.subset_univ _) hx⟩] at hh
      exact hh
    · intro x hx y hy a b ha hb hab
      change l x = 1 at hx
      change l y = 1 at hy
      change l _ = 1
      simp [map_add, map_smul, hx, hy, hab]
  have nz (x : ↥T.space) : (x : E) ≠ 0 := by
    obtain ⟨s, hs, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.mp x.property
    obtain ⟨l, hl⟩ := slice s hs
    intro he
    simpa [he] using hl x hx
  let f : ↥T.space → Sphere2 := fun x => ⟨‖(x : E)‖⁻¹ • (x : E), by
    simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (nz x))]⟩
  have inj (s) (hs : s ∈ T.faces) : Set.InjOn (fun x : E => ‖x‖⁻¹ • x) (convexHull ℝ (s : Set E)) := by
    intro x hx y hy he
    obtain ⟨l, hl⟩ := slice s hs
    have hn := congrArg l he
    simp [map_smul, hl x hx, hl y hy] at hn
    have hx0 : x ≠ 0 := by
      intro hx0
      simpa [hx0] using hl x hx
    change ‖x‖⁻¹ • x = ‖y‖⁻¹ • y at he
    rw [← hn] at he
    have hh := congrArg (fun z : E => ‖x‖ • z) he
    simpa [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx0)] using hh
  have bij : Function.Bijective f := by
    constructor
    · intro x y he
      obtain ⟨s, hs, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.mp x.property
      obtain ⟨t, ht, hy⟩ := Geometry.SimplicialComplex.mem_space_iff.mp y.property
      have hp : f x ∈ sphericalFace (s : Set E) ∩ sphericalFace (t : Set E) :=
        ⟨⟨x, hx, rfl⟩, ⟨y, hy, congrArg Subtype.val he.symm⟩⟩
      rw [h.common_faces s hs t ht] at hp
      obtain ⟨z, hz, hz'⟩ := hp
      apply Subtype.ext
      exact (inj s hs hx (convexHull_mono Set.inter_subset_left hz) hz'.symm).trans
        (inj t ht (convexHull_mono Set.inter_subset_right hz) hy (hz'.trans (congrArg Subtype.val he)))
    · intro p
      obtain ⟨s, hs, x, hx, he⟩ := h.cover p
      exact ⟨⟨x, Geometry.SimplicialComplex.mem_space_iff.mpr ⟨s, hs, hx⟩⟩, Subtype.ext he⟩
  have hc : IsCompact T.space := h.finite_faces.isCompact_biUnion
    (fun s _ => s.finite_toSet.isCompact_convexHull ℝ)
  let := isCompact_iff_compactSpace.mp hc
  have cf : Continuous f := Continuous.subtype_mk
    ((continuous_subtype_val.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (nz x))).smul continuous_subtype_val) _
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f bij) cf, fun _ => rfl⟩
