import OMAStatements.S_mo_65724
import Mathlib

-- Problem: mo-65724
-- Upstream: https://mathoverflow.net/questions/65724
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_65724.main := by
  classical
  intro G _ H h
  let χ : G →* ℤˣ :=
    { toFun := fun g => if g ∈ H then 1 else -1
      map_one' := if_pos H.one_mem
      map_mul' := by
        intro a b
        by_cases ha : a ∈ H <;> by_cases hb : b ∈ H <;>
          simp [Subgroup.mul_mem_iff_of_index_two h, ha, hb] }
  exact ⟨Subgroup.normal_of_index_eq_two h, χ, fun _ =>
    ⟨fun hg => if_pos hg, fun hg => if_neg hg⟩⟩
