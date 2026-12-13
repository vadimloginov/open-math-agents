import OMAStatements.S_mo_471046
import Mathlib

-- Problem: mo-471046
-- Upstream: https://mathoverflow.net/questions/471046
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_471046.main := by
  intro α _ _ _ decomp f
  have preserve (l : α) (hl : Order.IsSuccPrelimit l) : Order.IsSuccPrelimit (f l) := by
    apply Order.isSuccPrelimit_of_succ_ne
    intro b
    obtain ⟨a, rfl⟩ := f.surjective b
    rw [← f.map_succ]
    exact f.injective.ne (hl.succ_ne a)
  constructor
  · intro l n hl
    refine ⟨f l, preserve l hl, ?_⟩
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', f.map_succ, ih]
  · intro x
    obtain ⟨l, n, hl, rfl⟩ := decomp x
    induction n with
    | zero => exact ((preserve l hl).succ_ne l).symm
    | succ n ih =>
      rw [Function.iterate_succ_apply', f.map_succ]
      exact Order.succ_injective.ne ih
