import OMAStatements.S_mo_322225
import Mathlib

-- Problem: mo-322225
-- Upstream: https://mathoverflow.net/questions/322225
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_322225.main := by
  intro k
  constructor
  · intro φ _ hs
    obtain ⟨x, hx⟩ := hs.nonempty
    change φ x ≠ 0 at hx
    have hp : ∃ y, 0 < φ y := by
      rcases lt_or_gt_of_ne hx with h | h
      · exact ⟨-x, by rw [map_neg]; exact neg_pos.mpr h⟩
      · exact ⟨x, h⟩
    obtain ⟨y, hy⟩ := hp
    have hn : φ (-y) < 0 := by rw [map_neg]; exact neg_neg_of_pos hy
    obtain ⟨z, hz, he⟩ := hs.isPreconnected.intermediate_value
      (a := -y) (b := y) hn.ne hy.ne'
      φ.continuous_of_finiteDimensional.continuousOn (show (0 : ℝ) ∈ Set.Icc (φ (-y)) (φ y) from
        ⟨hn.le, hy.le⟩)
    exact hz he
  · intro V hV
    apply isPathConnected_compl_of_one_lt_codim
    rw [← Module.finrank_eq_rank]
    have h := V.finrank_quotient_add_finrank
    rw [Module.finrank_pi, Fintype.card_fin] at h
    norm_cast
    omega
