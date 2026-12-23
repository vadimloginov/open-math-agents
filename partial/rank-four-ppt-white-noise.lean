import OMAStatements.S_rank_four_ppt_white_noise
import Mathlib
-- ID: rank-four-ppt-white-noise
-- UTC: 2026-12-23T18:09:43Z
-- SHA: b1ac848d99d3219c59357a99e542f7526a0e1d31
-- Model: GPT-6
-- Exact dual criterion. It remains to derive the scalar bound from PPT
-- and rank four, or exhibit a functional and state violating it.
open OMA.S_rank_four_ppt_white_noise
open scoped Matrix

local notation "Mat" => Matrix Qubit3 Qubit3 ℂ

theorem OMA.partial_1 (ρ : Mat) :
    IsFullySeparable (whiteNoiseMix lambda0 ρ) ↔
    ∀ (F : Mat →L[ℝ] ℝ) (u : ℝ), (∀ P ∈ pureProductProjectors, F P ≤ u) →
      F ρ ≤ Real.sqrt 2 * u - (Real.sqrt 2 - 1) / 8 * F 1 := by
  classical
  have hc : IsCompact {v | IsUnitVec2 v} := by
    refine (isCompact_closedBall (0 : Fin 2 → ℂ) 1).of_isClosed_subset ?_ ?_
    · exact isClosed_eq (f := fun v : Fin 2 → ℂ => ∑ i, ‖v i‖ ^ 2)
        (by fun_prop) continuous_const
    · intro v hv
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      have h : ‖v i‖ ^ 2 ≤ 1 := by
        change ∑ j, ‖v j‖ ^ 2 = 1 at hv
        rw [← hv]
        exact Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      nlinarith
  have hp : IsCompact pureProductProjectors := by
    let V := {v | IsUnitVec2 v}
    have he : pureProductProjectors = (fun t => productProjector t.1 t.2.1 t.2.2) ''
        (V ×ˢ V ×ˢ V) := by
      ext P
      constructor
      · rintro ⟨a,b,c,ha,hb,hc,rfl⟩
        exact ⟨(a,b,c), ⟨ha,hb,hc⟩, rfl⟩
      · rintro ⟨⟨a,b,c⟩, ⟨ha,hb,hc⟩, rfl⟩
        exact ⟨a,b,c,ha,hb,hc,rfl⟩
    rw [he]
    apply (hc.prod (hc.prod hc)).image
    apply continuous_matrix
    intro i j
    simp only [productProjector, Matrix.of_apply, productVec]
    fun_prop
  have closed : IsClosed (convexHull ℝ pureProductProjectors) := by
    let N := Module.finrank ℝ Mat + 1
    let T (n : ℕ) := (fun t : (Fin n → ℝ) × (Fin n → Mat) =>
      ∑ i, t.1 i • t.2 i) '' (stdSimplex ℝ (Fin n) ×ˢ
        {z | ∀ i, z i ∈ pureProductProjectors})
    have he : convexHull ℝ pureProductProjectors = ⋃ n ∈ Set.Iic N, T n := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_Iic]
      constructor
      · intro hx
        obtain ⟨ι, inst, z, w, hz, hi, hw, hs, hx⟩ :=
          eq_pos_convex_span_of_mem_convexHull hx
        let e := (Fintype.equivFin ι).symm
        refine ⟨Fintype.card ι, hi.card_le_finrank_succ.trans
          (Nat.add_le_add_right (Submodule.finrank_le _) 1),
          (w ∘ e, z ∘ e), ⟨⟨fun i => (hw _).le, (e.sum_comp w).trans hs⟩,
          fun i => hz ⟨e i, rfl⟩⟩, ?_⟩
        exact (e.sum_comp (fun i => w i • z i)).trans hx
      · rintro ⟨n, _, ⟨w,z⟩, ⟨⟨hw,hs⟩,hz⟩,rfl⟩
        exact mem_convexHull_of_exists_fintype w z hw hs hz rfl
    rw [he]
    apply IsCompact.isClosed
    apply (Set.finite_Iic N).isCompact_biUnion
    intro n _
    exact ((isCompact_stdSimplex ℝ (Fin n)).prod
      (isCompact_pi_infinite (fun _ : Fin n => hp))).image
        (f := fun t => ∑ i, t.1 i • t.2 i) (by fun_prop)
  have scalar (F : Mat →L[ℝ] ℝ) (u : ℝ) :
      F (whiteNoiseMix lambda0 ρ) ≤ u ↔
      F ρ ≤ Real.sqrt 2 * u - (Real.sqrt 2 - 1) / 8 * F 1 := by
    simp only [whiteNoiseMix, lambda0, Complex.coe_smul, map_add, map_smul,
      smul_eq_mul, sub_sub_cancel]
    have h : 0 < Real.sqrt 2 := by positivity
    rw [← mul_le_mul_iff_right₀ h]
    have he : Real.sqrt 2 * ((Real.sqrt 2)⁻¹ * F ρ +
        (1 - (Real.sqrt 2)⁻¹) / 8 * F 1) =
        F ρ + (Real.sqrt 2 - 1) / 8 * F 1 := by field_simp
    rw [he, le_sub_iff_add_le]
  constructor
  · intro hm F u hu
    apply (scalar F u).mp
    exact convexHull_min (t := {x | F x ≤ u}) (fun x hx => hu x hx)
      (convex_halfSpace_le F.toLinearMap.isLinear u) hm
  · intro h
    by_contra hn
    letI : LocallyConvexSpace ℝ Mat := inferInstanceAs (LocallyConvexSpace ℝ (Qubit3 → Qubit3 → ℂ))
    obtain ⟨F,u,hF,hu⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ _) closed hn
    exact hu.not_ge ((scalar F u).mpr (h F u fun P hP =>
      (hF P (subset_convexHull ℝ _ hP)).le))
