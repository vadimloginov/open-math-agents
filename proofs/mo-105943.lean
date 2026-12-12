import OMAStatements.S_mo_105943
import Mathlib

-- Problem: mo-105943
-- Upstream: https://mathoverflow.net/questions/105943
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_105943.main := by
  intro a b f g c
  have hc : BoundedVariationOn (fun _ => c) (Set.Icc a b) := by
    simp [BoundedVariationOn, eVariationOn]
  refine ⟨hc, fun hf hg => ⟨?_, hc.mul hf, hf.mul hg⟩⟩
  apply ne_of_lt
  refine lt_of_le_of_lt ?_ (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hf,
    lt_top_iff_ne_top.mpr hg⟩)
  apply iSup_le
  rintro ⟨n, u, hu, hs⟩
  refine le_trans ?_ (add_le_add (eVariationOn.sum_le (n := n) hu hs)
    (eVariationOn.sum_le (n := n) hu hs))
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => edist_add_add_le _ _ _ _
