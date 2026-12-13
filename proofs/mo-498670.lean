import OMAStatements.S_mo_498670
import Mathlib

-- Problem: mo-498670
-- Upstream: https://mathoverflow.net/questions/498670
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_498670.main := by
  intro k A _ _ _ eps hnil
  have units (a : A) : IsUnit a ↔ eps a ≠ 0 := by
    constructor
    · exact fun h => (h.map eps).ne_zero
    intro h
    have hu := (hnil (1 - algebraMap k A (eps a)⁻¹ * a) (by
      rw [map_sub, map_one, map_mul, eps.commutes, Algebra.algebraMap_self_apply,
        inv_mul_cancel₀ h, sub_self])).isUnit_one_sub
    rw [sub_sub_cancel] at hu
    have hv := ((isUnit_iff_ne_zero.mpr h).map (algebraMap k A)).mul hu
    rwa [← mul_assoc, ← map_mul, mul_inv_cancel₀ h, map_one, one_mul] at hv
  have : Nontrivial A := ⟨0, 1, fun h => zero_ne_one (α := k) (by
    simpa only [map_zero, map_one] using congrArg eps h)⟩
  refine ⟨IsLocalRing.of_is_unit_or_is_unit_of_add_one ?_, units⟩
  intro a b hab
  rw [units, units]
  by_contra! h
  have he := congrArg eps hab
  rw [map_add, h.1, h.2, zero_add, map_one] at he
  exact zero_ne_one he
