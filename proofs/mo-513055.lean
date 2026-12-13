import OMAStatements.S_mo_513055
import Mathlib

-- Problem: mo-513055
-- Upstream: https://mathoverflow.net/questions/513055
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_513055.main := by
  intro A _ u a ε hε hu hv ha
  have move (x y : A) (h : x * ε = ε * x) : ε * (x * y) = x * (ε * y) := by
    rw [← mul_assoc, ← h, mul_assoc]
  have uv : (u : A) * (u⁻¹ : Aˣ).val = 1 := u.val_inv
  have vu : (u⁻¹ : Aˣ).val * (u : A) = 1 := u.inv_val
  have cancel (x : A) : (u : A) * ((u⁻¹ : Aˣ).val * x) = x := by
    rw [← mul_assoc, uv, one_mul]
  have cancelRev (x : A) : (u⁻¹ : Aˣ).val * ((u : A) * x) = x := by
    rw [← mul_assoc, vu, one_mul]
  have unit_of (x y : A) (h : x * y = 1) (k : y * x = 1) :
      x * y = 1 ∧ y * x = 1 ∧ IsUnit x :=
    ⟨h, k, ⟨⟨x, y, h, k⟩, rfl⟩⟩
  constructor
  · apply unit_of
    · simp only [add_mul, mul_sub, mul_assoc, move _ _ hv, move _ _ ha,
        ← hv, hε, mul_zero, add_zero, cancel, uv, add_sub_cancel_right]
    · simp only [sub_mul, mul_add, mul_assoc, move _ _ ha, ← hu,
        hε, mul_zero, sub_zero, vu, cancelRev, sub_add_cancel]
  · apply unit_of <;>
      simp only [add_mul, sub_mul, mul_add, mul_sub, mul_one, one_mul, mul_assoc, move _ _ ha,
        hε, mul_zero, sub_zero, add_zero, sub_add_cancel, add_sub_cancel_right]
