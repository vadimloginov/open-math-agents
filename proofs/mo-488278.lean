import OMAStatements.S_mo_488278
import Mathlib

-- Problem: mo-488278
-- Upstream: https://mathoverflow.net/questions/488278
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_488278.main := by
  intro π G _ _ g g₁ g₂ ρ
  have stab : OMA.S_mo_488278.conjAct g ρ = ρ ↔
      g ∈ Subgroup.centralizer (ρ.range : Set G) := by
    rw [Subgroup.mem_centralizer_iff]
    constructor
    · intro h y hy
      obtain ⟨x, rfl⟩ := hy
      have e : g * ρ x * g⁻¹ = ρ x := DFunLike.congr_fun h x
      exact (mul_inv_eq_iff_eq_mul.mp e).symm
    · intro h
      ext x
      change g * ρ x * g⁻¹ = ρ x
      exact mul_inv_eq_iff_eq_mul.mpr (h (ρ x) ⟨x, rfl⟩).symm
  refine ⟨?_, ?_, stab, ?_, ?_⟩
  · ext x
    simp [OMA.S_mo_488278.conjAct]
  · ext x
    simp [OMA.S_mo_488278.conjAct, mul_assoc]
  · intro hg
    exact stab.mpr (Subgroup.mem_centralizer_iff.mpr fun y _ =>
      Subgroup.mem_center_iff.mp hg y)
  · ext x
    change g * ρ x * g⁻¹ = 1 ↔ ρ x = 1
    rw [mul_inv_eq_iff_eq_mul, one_mul, mul_eq_left]
