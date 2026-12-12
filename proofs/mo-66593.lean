import OMAStatements.S_mo_66593
import Mathlib

-- Problem: mo-66593
-- Upstream: https://mathoverflow.net/questions/66593
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_66593.main := by
  intro α _ I hle hmono hid
  refine ⟨?_, ?_, ?_⟩
  · ext x
    change I x = x ↔ x ∈ Set.range I
    constructor
    · exact fun hx => ⟨x, hx⟩
    · rintro ⟨y, rfl⟩
      exact hid y
  · intro S hS
    refine le_antisymm (hle _) (sSup_le ?_)
    intro x hx
    have hfix : I x = x := hS hx
    exact hfix.ge.trans (hmono (le_sSup hx))
  · intro hmeet x y hx hy
    constructor
    · exact le_antisymm (hle _) (sup_le (hx.ge.trans (hmono le_sup_left))
        (hy.ge.trans (hmono le_sup_right)))
    · rw [hmeet, hx, hy]
