import OMAStatements.S_mo_245458
import Mathlib

-- Problem: mo-245458
-- Upstream: https://mathoverflow.net/questions/245458
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_245458.main := by
  constructor
  · intro M _ K hc hn x _
    exact hc.exists_infDist_eq_dist hn x
  · let K : Set ℝ := {-1, 1}
    have hc : IsCompact K := (Set.finite_singleton (1 : ℝ)).insert (-1) |>.isCompact
    have hn : K.Nonempty := ⟨-1, Set.mem_insert _ _⟩
    have he : dist (0 : ℝ) (-1) = dist (0 : ℝ) 1 := by norm_num [Real.dist_eq]
    obtain ⟨z, hz, hd⟩ := hc.exists_infDist_eq_dist hn 0
    refine ⟨K, 0, hc, hn, by norm_num [K], -1, by simp [K], 1, by simp [K],
      by norm_num, ?_⟩
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact ⟨hd, hd.trans he⟩
    · have h : z = 1 := hz
      subst z
      exact ⟨hd.trans he.symm, hd⟩
