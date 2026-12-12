import OMAStatements.S_mo_266787
import Mathlib

-- Problem: mo-266787
-- Upstream: https://mathoverflow.net/questions/266787
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Cardinal OMA.S_mo_266787

theorem OMA.solution : type_of% @OMA.S_mo_266787.main := by
  intro h
  constructor
  · intro μ hμ
    rw [← h (Order.succ μ) (hμ.trans_lt (Order.lt_succ μ)) (isRegular_succ hμ)]
    unfold powLt
    have bound (ν : {ν : Cardinal.{0} // ν < Order.succ μ}) :
        (2 : Cardinal.{0}) ^ ν.val ≤ 2 ^ μ :=
      power_le_power_left two_ne_zero (Order.lt_succ_iff.mp ν.property)
    refine le_antisymm ?_ (ciSup_le' bound)
    exact le_ciSup (f := fun ν : {ν : Cardinal.{0} // ν < Order.succ μ} =>
      (2 : Cardinal.{0}) ^ ν.val)
      ⟨2 ^ μ, Set.forall_mem_range.mpr bound⟩ ⟨μ, Order.lt_succ μ⟩
  · rintro ⟨κ, hκ, reg, strong⟩
    apply (Order.lt_succ κ).not_ge
    rw [← h κ hκ reg]
    exact ciSup_le' fun ν => (strong ν.val ν.property).le
