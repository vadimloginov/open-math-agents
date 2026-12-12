import OMAStatements.S_mo_377691
import Mathlib

-- Problem: mo-377691
-- Upstream: https://mathoverflow.net/questions/377691
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_377691

theorem OMA.solution : type_of% @OMA.S_mo_377691.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold doldInvolution
    fun_prop
  · rintro ⟨z, x⟩
    simp [doldInvolution]
  · intro p h
    have e : -p.2.val = p.2.val := congrArg (fun q => q.2.val) h
    have hz : p.2.val = 0 := by
      linear_combination -e / 2
    have hn := p.2.property
    simp [hz] at hn
  · intro c z x
    funext i
    simp [doldInvolution]
