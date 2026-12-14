import OMAStatements.S_mo_36108
import Mathlib

-- Problem: mo-36108
-- Upstream: https://mathoverflow.net/questions/36108
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_36108

namespace OMA.Aux_mo_36108

noncomputable def F (x : Euc 2) : Euc 1 :=
  Real.cos (Real.pi * x 0) • EuclideanSpace.single 0 1 +
  Real.sin (Real.pi * x 0) • EuclideanSpace.single 1 1

lemma smooth : ContDiff ℝ 1 F := by
  have h : ContDiff ℝ 1 (fun x : Euc 2 => x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).contDiff
  unfold F
  fun_prop

lemma unitF (x : Euc 2) : F x ∈ Sphere 1 := by
  rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, F, Real.cos_sq_add_sin_sq]

noncomputable def G (x : Euc 2) : Sphere 1 := ⟨F x, unitF x⟩

lemma contG : Continuous G := smooth.continuous.subtype_mk _

noncomputable def f : SphereMap 2 1 :=
  ⟨fun x => G x, contG.comp continuous_subtype_val⟩

lemma bounded : ∃ L, SphereBound f L := by
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : Euc 2) 1).exists_bound_of_continuousOn
    (smooth.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max C 0, le_max_right _ _, F, fun _ => rfl, smooth.contDiffOn, fun x =>
    ⟨fderiv ℝ F x, (smooth.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt, ?_⟩⟩
  intro v _
  exact ((fderiv ℝ F x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right ((hC x x.property).trans (le_max_left _ _)) (norm_nonneg v))

lemma stretch : classStretch f ≤ 0 := by
  apply csInf_le
  · exact ⟨0, by rintro L ⟨g, _, h⟩; exact h.1⟩
  refine ⟨ContinuousMap.const _ (G 0), ?_, le_rfl, fun _ => F 0, fun _ => rfl,
    contDiffOn_const, fun x => ⟨0, ?_, ?_⟩⟩
  · refine ⟨{
      toFun := fun z => G ((1 - (z.1 : ℝ)) • (z.2 : Euc 2))
      continuous_toFun := contG.comp (by fun_prop)
      map_zero_left := by intro x; simp [f]
      map_one_left := by intro x; simp
    }⟩
  · exact (hasFDerivAt_const _ _).hasFDerivWithinAt
  · simp

noncomputable def pt (i : Fin 3) : Sphere 2 :=
  ⟨EuclideanSpace.single i 1, by simp⟩

lemma different : F (pt 0) ≠ F (pt 1) := by
  intro h
  have e := congrArg (fun x : Euc 1 => x 0) h
  norm_num [F, pt] at e

end OMA.Aux_mo_36108

open OMA.Aux_mo_36108

theorem OMA.solution : type_of% @OMA.S_mo_36108.main := by
  refine ⟨2, 1, 1, by decide, by decide, f, f, bounded, ?_, ?_, ?_⟩
  · refine ⟨pt 0, rfl, ?_⟩
    intro q _ _ hq
    have hp : ∀ a : HomotopyGroup.Pi 2 (Sphere 1) (f (pt 0)), a = a ^ (1 : ℕ) := fun a => (pow_one a).symm
    exact hp ⟦loopOf f q (pt 0) hq⟧
  · exact ⟨F, smooth.contDiffOn, fun x _ => unitF x, fun _ => rfl⟩
  · intro H hH hB
    have mem (x : Sphere 2) : (x : Euc 2) ∈ disk 2 :=
      Metric.sphere_subset_closedBall x.property
    have h := Convex.norm_image_sub_le_of_norm_fderivWithin_le
      (hH.1.differentiableOn one_ne_zero) hB (convex_closedBall _ _)
      (mem (pt 1)) (mem (pt 0))
    rw [hH.2.2, hH.2.2, Nat.cast_one, one_mul] at h
    exact different (sub_eq_zero.mp (norm_le_zero_iff.mp
      (h.trans (mul_nonpos_of_nonpos_of_nonneg stretch (norm_nonneg _)))))
