import OMAStatements.S_mo_140287
import Mathlib

-- Problem: mo-140287
-- Upstream: https://mathoverflow.net/questions/140287
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_140287.main := by
  intro h hc hd h0 x hx
  rcases lt_or_gt_of_ne hx with hn | hp
  · have hs := hc.slope_lt_of_hasDerivAt (Set.mem_univ _) (Set.mem_univ _) hn hd
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hn), zero_mul, h0] at hs
    exact sub_neg.mp hs
  · have hs := hc.lt_slope_of_hasDerivAt (Set.mem_univ _) (Set.mem_univ _) hp hd
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hp), zero_mul, h0] at hs
    exact sub_pos.mp hs
