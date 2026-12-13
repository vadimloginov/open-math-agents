import OMAStatements.S_mo_163318
import Mathlib

-- Problem: mo-163318
-- Upstream: https://mathoverflow.net/questions/163318
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_163318.main := by
  intro G _ _ hres hsimple
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨N, hn, hf, hgN⟩ := hres g hg
  rcases hn.eq_bot_or_eq_top with h | h
  · subst N
    have : Finite G := Finite.of_surjective _ (QuotientGroup.quotientBot (G := G)).surjective
    exact not_finite G
  · exact hgN (h ▸ Subgroup.mem_top g)
