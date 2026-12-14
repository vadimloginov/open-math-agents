import OMAStatements.S_mo_181718
import Mathlib

-- Problem: mo-181718
-- Upstream: https://mathoverflow.net/questions/181718
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_181718.main := by
  intro R inst I hz
  have hinv (x : R) (hx : x ∈ I) : (1 + x) * (1 - x) = 1 := by
    rw [show (1 + x) * (1 - x) = 1 - x * x by ring, hz x hx x hx, sub_zero]
  let f : Multiplicative I → OMA.S_mo_181718.onePlusSubgroup R I := fun x =>
    ⟨⟨1 + x.toAdd.val, 1 - x.toAdd.val, hinv _ x.toAdd.property,
      (mul_comm _ _).trans (hinv _ x.toAdd.property)⟩, by
        change 1 + x.toAdd.val - 1 ∈ I
        rw [add_sub_cancel_left]
        exact x.toAdd.property⟩
  refine ⟨hinv, ⟨{ toFun := f
                   invFun := fun u => Multiplicative.ofAdd ⟨(u.val : R) - 1, u.property⟩
                   left_inv := ?_
                   right_inv := ?_
                   map_mul' := ?_ }, fun _ => rfl⟩⟩
  · intro x
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    change 1 + x.toAdd.val - 1 = x.toAdd.val
    exact add_sub_cancel_left _ _
  · intro u
    apply Subtype.ext
    apply Units.ext
    change 1 + ((u.val : R) - 1) = (u.val : R)
    exact add_sub_cancel _ _
  · intro x y
    apply Subtype.ext
    apply Units.ext
    change 1 + (x.toAdd.val + y.toAdd.val) = (1 + x.toAdd.val) * (1 + y.toAdd.val)
    rw [add_mul, mul_add x.toAdd.val, hz _ x.toAdd.property _ y.toAdd.property]
    ring
