import OMAStatements.S_mo_419638
import Mathlib

-- Problem: mo-419638
-- Upstream: https://mathoverflow.net/questions/419638
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

universe u


theorem OMA.S_mo_419638.main : type_of% @_root_.main.{u} := @_root_.main.{u}

open Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_419638.main := by
  intro W V hW h
  apply hW
  rw [small_iff_lift_mk_lt_univ, lift_id]
  apply h.trans_le
  let f : Ordinal → Set ZFSet := fun o => (ZFSet.vonNeumann o : Set ZFSet)
  have hs : V ⊆ ⋃ o, f o := by
    intro x _
    exact Set.mem_iUnion.mpr (ZFSet.exists_mem_vonNeumann x)
  refine (mk_le_mk_of_subset hs).trans ((mk_iUnion_le f).trans ?_)
  rw [mk_ordinal]
  refine (mul_le_mul' le_rfl ?_).trans (mul_eq_self aleph0_lt_univ.le).le
  apply ciSup_le
  intro o
  have ht : Small.{_} (f o) := ZFSet.small_coe _
  rw [small_iff_lift_mk_lt_univ, lift_id] at ht
  exact ht.le
