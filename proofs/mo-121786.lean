import OMAStatements.S_mo_121786
import Mathlib

-- Problem: mo-121786
-- Upstream: https://mathoverflow.net/questions/121786
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_121786.main := by
  intro W E F _ _ _ _ _ _ J hJ f
  let L := J.toLinearMap
  obtain ⟨s, hs⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  have sec (x : LinearMap.range L) : J (s x) = x.val :=
    congrArg Subtype.val (LinearMap.congr_fun hs x)
  have bound (x : LinearMap.range L) : ‖(f.toLinearMap.comp s) x‖ ≤ ‖f‖ * ‖x‖ := by
    simpa only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, ← hJ (s x), sec x,
      Submodule.coe_norm] using f.le_opNorm (s x)
  let a := (f.toLinearMap.comp s).mkContinuous ‖f‖ bound
  obtain ⟨g, hg, hn⟩ := exists_extension_norm_eq (LinearMap.range L) a
  have gb (x : E × F) : ‖g x‖ ≤ ‖f‖ * ‖x‖ := by
    refine (g.le_opNorm x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [hn]
    exact a.opNorm_le_bound (norm_nonneg _) bound
  refine ⟨g.comp (ContinuousLinearMap.inl ℝ E F), g.comp (ContinuousLinearMap.inr ℝ E F),
    ?_, ?_, ?_, ?_⟩
  · intro w
    change f w = g ((J w).1, 0) + g (0, (J w).2)
    rw [← map_add]
    simp only [Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta]
    rw [show g (J w) = f (s (L.rangeRestrict w)) from hg (L.rangeRestrict w)]
    apply sub_eq_zero.mp
    rw [← map_sub, ← norm_eq_zero]
    apply le_antisymm _ (norm_nonneg _)
    refine (f.le_opNorm _).trans ?_
    rw [← hJ, map_sub, sec]
    change ‖f‖ * ‖J w - J w‖ ≤ 0
    simp
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    simpa [Prod.norm_def] using gb (x, 0)
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro y
    simpa [Prod.norm_def] using gb (0, y)
  · rintro ⟨x, y⟩
    change |g (x, 0) + g (0, y)| ≤ ‖f‖ * ‖(x, y)‖
    rw [← map_add, ← Real.norm_eq_abs]
    simpa using gb (x, y)
