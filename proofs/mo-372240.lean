import OMAStatements.S_mo_372240
import Mathlib

-- Problem: mo-372240
-- Upstream: https://mathoverflow.net/questions/372240
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_372240.main) := by
  rintro ⟨e, a, b, k, _, hk, hperiod, hleast⟩
  have hzero : OMA.S_mo_372240.IsPeriodOn e 0 (Set.Icc a b) := by
    intro x hx
    obtain ⟨y, _, hy⟩ := hperiod x hx
    exact ⟨y, hy, hy⟩
  exact (by omega : ¬ k ≤ 0) (hleast 0 hzero)
