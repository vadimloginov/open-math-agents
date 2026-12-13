import OMAStatements.S_mo_194087
import Mathlib

-- Problem: mo-194087
-- Upstream: https://mathoverflow.net/questions/194087
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_194087.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro δ κ κ' h hc I F hf hF
    exact hc I F hf (fun J hj => hF J (lt_of_lt_of_le hj h))
  · intro δ' δ κ h hc I F hf hF
    obtain ⟨U, hu, hU⟩ := hc I F hf hF
    exact ⟨U, hu, fun J hj => hU J (lt_of_lt_of_le hj h)⟩
  · intro κ I F hf _
    obtain ⟨U, hu⟩ := Ultrafilter.exists_le F
    refine ⟨U, hu, ?_⟩
    intro J hj S hs
    have : Finite J := Cardinal.mk_lt_aleph0_iff.mp hj
    exact Filter.iInter_mem.mpr hs
