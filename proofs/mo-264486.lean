import OMAStatements.S_mo_264486
import Mathlib

-- Problem: mo-264486
-- Upstream: https://mathoverflow.net/questions/264486
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Filter
open scoped Topology


theorem OMA.solution : type_of% @OMA.S_mo_264486.main := by
  intro X _
  refine ⟨fun _ _ h => h.is_zero_at_infty, ?_, ?_⟩
  · intro f hc ht
    let g : ZeroAtInftyContinuousMap X ℝ := ⟨⟨f, hc⟩, ht⟩
    refine ⟨‖g.toBCF‖, fun x => ?_⟩
    rw [← Real.norm_eq_abs]
    exact g.toBCF.norm_coe_le_norm x
  · dsimp only
    refine ⟨tendsto_const_nhds, ?_, ?_, ?_, ?_⟩
    · intro f hf g hg
      simpa only [zero_add] using! hf.add hg
    · intro f hf g hg
      simpa only [zero_mul] using! hf.mul hg
    · intro c f hf
      simpa only [smul_zero] using! hf.const_smul c
    · convert ZeroAtInftyContinuousMap.isClosed_range_toBCF (α := X) (β := ℝ) using 1
      ext f
      constructor
      · intro hf
        exact ⟨⟨f.toContinuousMap, hf⟩, rfl⟩
      · rintro ⟨g, rfl⟩
        exact zero_at_infty g
