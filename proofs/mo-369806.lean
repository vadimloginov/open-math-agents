import OMAStatements.S_mo_369806
import Mathlib

-- Problem: mo-369806
-- Upstream: https://mathoverflow.net/questions/369806
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_369806.main := by
  intro G X _ _ _ _ _ _
  have h : IsProperMap (fun p : G × X => (p.1 • p.2, p.2)) :=
    isProperMap_of_comp_of_t2
      ((continuous_fst.smul continuous_snd).prodMk continuous_snd)
      continuous_snd (isProperMap_snd_of_compactSpace (X := G) (Y := X))
  exact ⟨h, fun _ hK => h.isCompact_preimage hK⟩
