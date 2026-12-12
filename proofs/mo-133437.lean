import OMAStatements.S_mo_133437
import Mathlib

-- Problem: mo-133437
-- Upstream: https://mathoverflow.net/questions/133437
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_133437.main := by
  intro ω ω' _ h'
  refine ⟨ω.bind (fun k => ω'.map (Prod.mk k)), fun _ => Iff.rfl, ?_⟩
  intro F hF hm
  change {k : ℕ | {n : ℕ | (k, n) ∈ F} ∈ ω'} ∈ ω at hm
  obtain ⟨k, hk⟩ := Filter.nonempty_of_mem hm
  have hs : {n : ℕ | (k, n) ∈ F}.Finite :=
    (hF.image Prod.snd).subset fun n hn => ⟨(k, n), hn, rfl⟩
  obtain ⟨n, _, he⟩ := Ultrafilter.eq_pure_of_finite_mem hs (show {n : ℕ | (k, n) ∈ F} ∈ ω' from hk)
  apply h' n
  rw [he]
  exact Set.mem_singleton n
