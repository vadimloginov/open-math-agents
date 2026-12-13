import OMAStatements.S_mo_333186
import Mathlib

-- Problem: mo-333186
-- Upstream: https://mathoverflow.net/questions/333186
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_333186.main := by
  intro K E _ _ _ α e h
  have one (x : LinearMap.ker α) : α (x.val + e) = 1 := by
    rw [map_add, LinearMap.mem_ker.mp x.property, zero_add, h]
  have nz (x : LinearMap.ker α) : x.val + e ≠ 0 := by
    intro hx
    have := one x
    rw [hx, map_zero] at this
    exact zero_ne_one this
  let f (x : LinearMap.ker α) := Projectivization.mk K (x.val + e) (nz x)
  have scale (x : LinearMap.ker α) :
      ∃ a : K, a ≠ 0 ∧ (f x).rep = a • (x.val + e) := by
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K _ (nz x)
    exact ⟨a, a.ne_zero, ha.symm⟩
  have good (x : LinearMap.ker α) : α (f x).rep ≠ 0 := by
    obtain ⟨a, ha, hx⟩ := scale x
    rwa [hx, map_smul, one, smul_eq_mul, mul_one]
  refine ⟨⟨fun x => ⟨f x, good x⟩,
    fun p => ⟨(α p.val.rep)⁻¹ • p.val.rep - e, ?_⟩, ?_, ?_⟩⟩
  · rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, inv_mul_cancel₀ p.property, h, sub_self]
  · intro x
    apply Subtype.ext
    change (α (f x).rep)⁻¹ • (f x).rep - e = x.val
    obtain ⟨a, ha, hx⟩ := scale x
    rw [hx, map_smul, one, smul_eq_mul, mul_one, smul_smul, inv_mul_cancel₀ ha,
      one_smul, add_sub_cancel_right]
  · intro p
    apply Subtype.ext
    refine Eq.trans ?_ p.val.mk_rep
    apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).2
    exact ⟨(α p.val.rep)⁻¹, (sub_add_cancel _ e).symm⟩
