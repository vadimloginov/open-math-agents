import OMAStatements.S_mo_352170
import Mathlib

-- Problem: mo-352170
-- Upstream: https://mathoverflow.net/questions/352170
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_352170.main := by
  intro T inst hPruned hNoChain
  have impossible (t : T) : False := by
    choose nextElem hnext using hPruned
    let f : ℕ → T := Nat.rec t (fun _ x => nextElem x)
    exact hNoChain ⟨f, strictMono_nat_of_lt_succ fun n => hnext (f n)⟩
  refine ⟨?_, ?_, ?_⟩
  · intro U _ hU
    exact (impossible hU.choose).elim
  · intro U hU
    exact (impossible (hU.1 0).2.choose).elim
  · intro U hU
    exact (impossible (hU.1 0).2.choose).elim
