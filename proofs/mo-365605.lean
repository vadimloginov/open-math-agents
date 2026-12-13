import OMAStatements.S_mo_365605
import Mathlib

-- Problem: mo-365605
-- Upstream: https://mathoverflow.net/questions/365605
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_365605.main := by
  intro X Y _ f hf
  refine ⟨?_, ?_, ?_⟩
  · intro s hs x hx y hy
    exact hf.apply_eq_of_isPreconnected hs hx hy
  · intro x y hy
    exact hf.apply_eq_of_isPreconnected isConnected_connectedComponent.isPreconnected
      hy mem_connectedComponent
  · rintro ⟨a⟩
    refine ⟨{x | f x = f a}, hf.isOpen_fiber (f a), ⟨a, rfl⟩, ?_⟩
    intro x hx y hy
    exact Eq.trans hx (Eq.symm hy)
