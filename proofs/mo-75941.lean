import OMAStatements.S_mo_75941
import Mathlib

-- Problem: mo-75941
-- Upstream: https://mathoverflow.net/questions/75941
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_75941.main := by
  intro G α inst N hN ϑ hclass
  let c (g : G) (x : N) : N := ⟨g * x.1 * g⁻¹, hN.conj_mem x.1 x.2 g⟩
  have unit (x : N) : c 1 x = x := by
    apply Subtype.ext
    simp [c]
  have comp (a b : G) (x : N) : c (a * b) x = c a (c b x) := by
    apply Subtype.ext
    simp [c, mul_assoc]
  refine ⟨{ carrier := {g | ∀ x : N, ϑ (c g x) = ϑ x}
            one_mem' := ?_
            mul_mem' := ?_
            inv_mem' := ?_ }, fun _ => Iff.rfl, ?_⟩
  · intro a b ha hb x
    exact (congrArg ϑ (comp a b x)).trans ((ha (c b x)).trans (hb x))

  · intro x
    rw [unit]
  · intro a ha x
    have e : ϑ (c a (c a⁻¹ x)) = ϑ (c a⁻¹ x) := ha _
    rw [← comp, mul_inv_cancel, unit] at e
    exact e.symm
  · intro g hg x
    exact hclass x ⟨g, hg⟩
