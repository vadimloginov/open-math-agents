import OMAStatements.S_mo_154432
import Mathlib

-- Problem: mo-154432
-- Upstream: https://mathoverflow.net/questions/154432
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_154432

theorem OMA.solution : type_of% @OMA.S_mo_154432.main := by
  classical
  intro n k v t hv
  constructor
  · rintro ⟨A, hA⟩
    unfold Covers at hA
    choose c hc using hA
    refine ⟨SimpleGraph.Coloring.mk c ?_⟩
    rintro p q ⟨j, hp, hq, hne⟩ he
    apply hne
    exact (hc p ⟨j, hp⟩).symm.trans
      ((congrArg (fun i => A i j) he).trans (hc q ⟨j, hq⟩))
  · rintro ⟨c⟩
    have cell (i : Fin n) (j : Fin k) :
        ∃ a : Fin v, ∀ p : Interaction k v t, c p = i →
          ∀ h : j ∈ p.cols, a = p.symbol ⟨j, h⟩ := by
      by_cases h : ∃ p : Interaction k v t, c p = i ∧ j ∈ p.cols
      · obtain ⟨p, hi, hp⟩ := h
        refine ⟨p.symbol ⟨j, hp⟩, ?_⟩
        intro q hq hj
        by_contra hne
        exact c.valid (show (conflictGraph k v t).Adj p q from
          ⟨j, hp, hj, hne⟩) (hi.trans hq.symm)
      · exact ⟨⟨0, hv⟩, fun p hi hp => (h ⟨p, hi, hp⟩).elim⟩
    choose A hA using cell
    exact ⟨A, fun p => ⟨c p, fun j => hA (c p) j p rfl j.property⟩⟩
