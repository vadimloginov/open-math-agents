import OMAStatements.S_mo_484670
import Mathlib

-- Problem: mo-484670
-- Upstream: https://mathoverflow.net/questions/484670
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_484670.main := by
  intro V _ _ G _
  refine ⟨G.isSymm_lapMatrix ℝ, ?_, G.lapMatrix_mulVec_const_eq_zero,
    fun _ => G.lapMatrix_mulVec_eq_zero_iff_forall_adj, ?_⟩
  · intro x
    rw [← Matrix.toLinearMap₂'_apply' (T := ℝ), G.lapMatrix_toLinearMap₂' (R := ℝ) x]
    constructor
    · ring
    · positivity
  · intro hG x
    rw [G.lapMatrix_mulVec_eq_zero_iff_forall_reachable]
    constructor
    · intro h
      obtain ⟨u⟩ := hG.nonempty
      exact ⟨x u, fun v => h v u (hG v u)⟩
    · rintro ⟨c, hc⟩ u v _
      exact (hc u).trans (hc v).symm
