import OMAStatements.S_mo_177326
import Mathlib

-- Problem: mo-177326
-- Upstream: https://mathoverflow.net/questions/177326
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_177326.main := by
  intro L inst D hd
  let cut : L → Set D := fun x => {d | d.val < x}
  have sep : ∀ x y : L, x < y → cut x ≠ cut y := by
    intro x y hxy heq
    obtain ⟨d, hdD, hxd, hdy⟩ := hd x y hxy
    have hm : (⟨d, hdD⟩ : D) ∈ cut x := by
      rw [heq]
      exact hdy
    exact (not_lt_of_ge hxd.le) hm
  rw [← Cardinal.mk_set]
  apply Cardinal.mk_le_of_injective (f := cut)
  intro x y heq
  exact le_antisymm (le_of_not_gt fun h => sep y x h heq.symm)
    (le_of_not_gt fun h => sep x y h heq)
