import OMAStatements.S_mo_283443
import Mathlib

-- Problem: mo-283443
-- Upstream: https://mathoverflow.net/questions/283443
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Cardinal Ordinal Order

theorem OMA.solution : type_of% @OMA.S_mo_283443.main := by
  have hω : (ℵ_ (ω : Ordinal.{0})).ord.cof = ℵ₀ := by
    rw [ord_aleph, cof_omega isSuccLimit_omega0, cof_omega0]
  refine ⟨fun _ h => lt_cof_ord_power h one_lt_two, ⟨hω, ?_⟩, ?_⟩
  · intro he
    have h := lt_cof_ord_power (a := ℵ₀) (b := (2 : Cardinal.{0})) le_rfl one_lt_two
    rw [he, hω] at h
    exact lt_irrefl _ h
  · intro κ h
    rw [ord_aleph, cof_omega (isSuccLimit_ord (h.trans (le_succ κ))),
      (isRegular_succ h).cof_ord]
    exact ⟨rfl, lt_succ κ⟩
