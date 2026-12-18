import OMAStatements.S_mo_388985
import Mathlib

-- Problem: mo-388985
-- Upstream: https://mathoverflow.net/questions/388985
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_388985.main := by
  intro U hU star hstar A V hA hV F Ke Km hFA hFV hdF hdsF
  have hr : minSmoothness ℝ 2 ≤ (2 : WithTop ℕ∞) := by simp [minSmoothness_of_isRCLikeNormedField]
  have hu : UniqueDiffOn ℝ U := hU.uniqueDiffOn
  have hcl : ∀ x ∈ U, x ∈ U ∩ closure (interior U) := fun x hx =>
    ⟨hx, subset_closure (by rw [hU.interior_eq]; exact hx)⟩
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [← hdsF hx]
    have heq : Set.EqOn (fun y => star y (F y)) ((-1 : ℝ) • extDerivWithin V U) U := by
      intro y hy
      simp only [Pi.smul_apply, neg_one_smul]
      rw [hFV hy]
      exact hstar y hy _
    rw [extDerivWithin_congr' heq hx, extDerivWithin_smul _ _ (hu x hx),
      extDerivWithin_extDerivWithin_eqOn hV hr hu (hcl x hx)]
    simp
  · rw [← hdF hx, extDerivWithin_congr' hFA hx,
      extDerivWithin_extDerivWithin_eqOn hA hr hu (hcl x hx)]
