import OMAStatements.S_mo_499928
import Mathlib

-- Problem: mo-499928
-- Upstream: https://mathoverflow.net/questions/499928
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_499928.main := by
  intro V _ _ a b ha hb
  let values := fun S : Submodule ℝ V =>
    {r : ℝ | ∃ v ∈ S, v ≠ 0 ∧ r = a v v / b v v}
  have bound (S : Submodule ℝ V) : BddBelow (values S) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨v, _, hv, rfl⟩
    exact div_nonneg (ha v) (hb v hv).le
  have nested (S T : Submodule ℝ V) (hst : S ≤ T) (hs : ∃ v ∈ S, v ≠ 0) :
      sInf (values T) ≤ sInf (values S) := by
    obtain ⟨v, hv, hn⟩ := hs
    apply le_csInf (show (values S).Nonempty from ⟨_, v, hv, hn, rfl⟩)
    rintro _ ⟨w, hw, hwne, rfl⟩
    exact csInf_le (bound T) ⟨w, hst hw, hwne, rfl⟩
  refine ⟨fun S => nested S ⊤ le_top, nested, ?_⟩
  intro S u μ hu hn he
  exact csInf_le (bound S) ⟨u, hu, hn, (eq_div_iff (hb u hn).ne').2 (he u hu).symm⟩
