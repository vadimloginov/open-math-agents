import OMAStatements.S_mo_363469
import Mathlib

-- Problem: mo-363469
-- Upstream: https://mathoverflow.net/questions/363469
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_363469.main := by
  refine ⟨1, 2, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · unfold OMA.S_mo_363469.cone
    exact isConnected_range (by fun_prop)
  · intro t p q h1 h2
    unfold OMA.S_mo_363469.lineDim
    rcases p with _ | _ | p <;> rcases q with _ | _ | _ | q <;> simp_all <;> omega
  · rintro ⟨h, -⟩
    obtain ⟨u, -, hu⟩ := h 0 (by norm_num) (fun i j => if i = 1 ∧ j = 0 then 1 else 0)
      (by intro i j hv; by_cases hh : i = 1 ∧ j = 0 <;> simp_all)
    have e1 := congrFun (congrFun hu 1) 0
    have e2 := congrFun (congrFun hu 0) 1
    simp [OMA.S_mo_363469.eulerCup] at e1 e2
    rw [e2] at e1
    simp at e1
