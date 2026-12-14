import OMAStatements.S_mo_137760
import Mathlib

-- Problem: mo-137760
-- Upstream: https://mathoverflow.net/questions/137760
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_137760

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_137760.main) := by
  intro h
  let D : YoungDiagram := ⟨{(0, 0)}, by
    intro b a hab hb
    change b ∈ ({(0, 0)} : Finset (ℕ × ℕ)) at hb
    obtain rfl := Finset.mem_singleton.mp hb
    exact Finset.mem_singleton.mpr (le_antisymm hab bot_le)⟩
  have hc : D.cells = {(0, 0)} := rfl
  specialize h D (by rw [hc]; simp) (Complex.log 2) 0
  norm_num [hc, boxWeight, arm, leg, YoungDiagram.rowLen_eq_card,
    YoungDiagram.colLen_eq_card, YoungDiagram.row, YoungDiagram.col, Finset.filter_singleton,
    Complex.exp_neg, Complex.exp_log] at h
