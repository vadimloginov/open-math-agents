import OMAStatements.S_mo_306250
import Mathlib

-- Problem: mo-306250
-- Upstream: https://mathoverflow.net/questions/306250
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_306250.main := by
  intro G _ _ K R _
  have closed (f h : G → R) (hf : OMA.S_mo_306250.IsBiInvariant K f)
      (hh : OMA.S_mo_306250.IsBiInvariant K h) :
      OMA.S_mo_306250.IsBiInvariant K (OMA.S_mo_306250.conv f h) := by
    intro a b x
    unfold OMA.S_mo_306250.conv
    symm
    apply Fintype.sum_equiv (Equiv.mulLeft a.val)
    intro y
    have left := hf a 1 y
    have right := hh 1 b (y⁻¹ * x)
    simp only [Subgroup.coe_one, mul_one, one_mul] at left right
    change f y * h (y⁻¹ * x) = f (a.val * y) * h ((a.val * y)⁻¹ * (a.val * x * b.val))
    rw [left, show (a.val * y)⁻¹ * (a.val * x * b.val) = y⁻¹ * x * b.val by group, right]
  constructor
  · intro f h hf hh
    refine ⟨?_, ?_, closed f h hf hh⟩
    · intro a b x
      exact congrArg₂ (· + ·) (hf a b x) (hh a b x)
    · intro r a b x
      exact congrArg (r * ·) (hf a b x)
  · intro hinv f h hf hh
    have inv (p : G → R) (hp : OMA.S_mo_306250.IsBiInvariant K p) (x : G) :
        p x⁻¹ = p x := by
      obtain ⟨a, b, e⟩ := hinv x
      rw [e, hp a b x]
    funext x
    rw [← inv _ (closed f h hf hh) x]
    unfold OMA.S_mo_306250.conv
    apply Fintype.sum_equiv (Equiv.mulLeft x)
    intro y
    change f y * h (y⁻¹ * x⁻¹) = h (x * y) * f ((x * y)⁻¹ * x)
    rw [← mul_inv_rev, inv h hh, show (x * y)⁻¹ * x = y⁻¹ by group, inv f hf, mul_comm]
