import OMAStatements.S_mo_434497
import Mathlib

-- Problem: mo-434497
-- Upstream: https://mathoverflow.net/questions/434497
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_434497.main := by
  intro V _ _ _ R M α Bz hR _ hα hi hb hc f
  have hr : -R ≤ R := by linarith
  let A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun u v => ∫ z in (-R)..R, Bz z u v)
    (by
      intro x y v
      simp only [map_add]
      exact intervalIntegral.integral_add (hi x v) (hi y v))
    (by
      intro c u v
      simp only [map_smul]
      exact intervalIntegral.integral_smul c (fun z => Bz z u v))
    (by
      intro u x y
      simp only [map_add]
      exact intervalIntegral.integral_add (hi u x) (hi u y))
    (by
      intro c u v
      simp only [map_smul]
      exact intervalIntegral.integral_smul c (fun z => Bz z u v))
  have bound : ∀ u v, ‖A u v‖ ≤ (M * |R - -R|) * ‖u‖ * ‖v‖ := by
    intro u v
    change ‖∫ z in (-R)..R, Bz z u v‖ ≤ _
    rw [show M * |R - -R| * ‖u‖ * ‖v‖ = M * ‖u‖ * ‖v‖ * |R - -R| by ring]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro z hz
    rw [uIoc_of_le hr] at hz
    exact hb z (Ioc_subset_Icc_self hz) u v
  let B : V →L[ℝ] V →L[ℝ] ℝ := A.mkContinuous₂ _ bound
  have co : IsCoercive B := by
    refine ⟨2 * R * α, by positivity, fun u => ?_⟩
    change _ ≤ ∫ z in (-R)..R, Bz z u u
    calc
      _ = ∫ _z in (-R)..R, α * ‖u‖ * ‖u‖ := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
      _ ≤ _ := intervalIntegral.integral_mono_on hr intervalIntegrable_const
        (hi u u) (fun z hz => hc z hz u)
  let g := (InnerProductSpace.toDual ℝ V).symm f
  let T := co.continuousLinearEquivOfBilin
  have hg (v : V) : inner ℝ g v = f v := InnerProductSpace.toDual_symm_apply
  refine ⟨T.symm g, ?_, ?_⟩
  · intro v
    change B (T.symm g) v = f v
    rw [← co.continuousLinearEquivOfBilin_apply]
    change inner ℝ (T (T.symm g)) v = f v
    rw [T.apply_symm_apply, hg]
  · intro u hu
    apply T.injective
    rw [T.apply_symm_apply]
    exact (co.unique_continuousLinearEquivOfBilin (v := u)
      (fun w => (hg w).trans (hu w).symm)).symm
