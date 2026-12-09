import OMAStatements.S_mo_291016
import Mathlib

-- Problem: mo-291016
-- Upstream: https://mathoverflow.net/questions/291016
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux291016
open OMA.S_mo_291016

theorem free8 : spinFreeRank 8 - koFreeRank 8 = 1 := by decide +kernel

end OMA.Aux291016

theorem OMA.disproof : ¬ type_of% @OMA.S_mo_291016.main := by
  intro h
  have hinj := h 8 (Or.inl rfl)
  let i : Fin (OMA.S_mo_291016.spinFreeRank 8 - OMA.S_mo_291016.koFreeRank 8) :=
    ⟨0, by rw [OMA.Aux291016.free8]; exact Nat.one_pos⟩
  let x : OMA.S_mo_291016.SpinBordism 8 := (0, (fun _ => 1), 0)
  have hx : OMA.S_mo_291016.alpha 8 x = OMA.S_mo_291016.alpha 8 0 := rfl
  have := congrArg (fun z : OMA.S_mo_291016.SpinBordism 8 => z.2.1 i) (hinj hx)
  simp [x] at this
