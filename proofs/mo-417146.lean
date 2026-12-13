import OMAStatements.S_mo_417146
import Mathlib

-- Problem: mo-417146
-- Upstream: https://mathoverflow.net/questions/417146
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_417146

theorem OMA.solution : type_of% @OMA.S_mo_417146.main := by
  intro n L
  let S := {f : C(unitCube n, ℝ) | (∀ x, |f x| ≤ (L : ℝ)) ∧ LipschitzWith L f}
  apply ArzelaAscoli.isCompact_of_equicontinuous S
  · have he : ContinuousMap.toFun '' S =
        {f : unitCube n → ℝ | ∀ x, f x ∈ Set.Icc (-(L : ℝ)) (L : ℝ)} ∩
        {f | LipschitzWith L f} := by
      ext f
      constructor
      · rintro ⟨g, hg, rfl⟩
        exact ⟨fun x => abs_le.mp (hg.1 x), hg.2⟩
      · rintro ⟨hb, hl⟩
        exact ⟨⟨f, hl.continuous⟩, ⟨fun x => abs_le.mpr (hb x), hl⟩, rfl⟩
    rw [he]
    exact (isCompact_pi_infinite fun _ => isCompact_Icc).inter_right
      (isClosed_setOfPred_lipschitzWith L)
  · exact (LipschitzWith.uniformEquicontinuous (fun f : S => ⇑f.val) L
      (fun f => f.property.2)).equicontinuous
