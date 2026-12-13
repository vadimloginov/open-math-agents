import OMAStatements.S_mo_199049
import Mathlib

-- Problem: mo-199049
-- Upstream: https://mathoverflow.net/questions/199049
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_199049.main) := by
  intro h
  let a : OMA.S_mo_199049.HolomorphicGermAtZero :=
    ⟨_, id, differentiable_id, rfl⟩
  let b : OMA.S_mo_199049.HolomorphicGermAtZero :=
    ⟨_, fun _ => 0, differentiable_const _, rfl⟩
  have hab : a = b := h.1 (show OMA.S_mo_199049.evalAtZero a = OMA.S_mo_199049.evalAtZero b from rfl)
  have he : (id : ℂ → ℂ) =ᶠ[nhds (0 : ℂ)] (fun _ => 0) :=
    Filter.Germ.coe_eq.mp (congrArg Subtype.val hab)
  have hd := he.deriv_eq
  simp at hd
