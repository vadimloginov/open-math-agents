import OMAStatements.S_mo_453821
import Mathlib

-- Problem: mo-453821
-- Upstream: https://mathoverflow.net/questions/453821
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_453821.main := by
  intro M _ _ p hp hs C
  have unitL (x : C) : p * x.val = x.val := by
    calc
      _ = p * (p * x.val * p) := congrArg (p * ·) x.property.symm
      _ = x.val := by rw [← mul_assoc, ← mul_assoc, hp, x.property]
  have unitR (x : C) : x.val * p = x.val := by
    calc
      _ = p * x.val * p * p := congrArg (· * p) x.property.symm
      _ = x.val := by rw [mul_assoc, hp, x.property]
  let _ : Zero C := ⟨⟨0, by simp⟩⟩
  let _ : One C := ⟨⟨p, by rw [hp, hp]⟩⟩
  let _ : Add C := ⟨fun x y => ⟨x.val + y.val, by rw [mul_add, add_mul, x.property, y.property]⟩⟩
  let _ : Neg C := ⟨fun x => ⟨-x.val, by rw [mul_neg, neg_mul, x.property]⟩⟩
  let _ : Mul C := ⟨fun x y => ⟨x.val * y.val, by rw [← mul_assoc, unitL, mul_assoc, unitR]⟩⟩
  let _ : Ring C := {
    nsmul := nsmulRec
    zsmul := zsmulRec
    add_assoc := fun x y z => Subtype.ext (add_assoc x.val y.val z.val)
    add_comm := fun x y => Subtype.ext (add_comm x.val y.val)
    zero_add := fun x => Subtype.ext (zero_add x.val)
    add_zero := fun x => Subtype.ext (add_zero x.val)
    neg_add_cancel := fun x => Subtype.ext (neg_add_cancel x.val)
    mul_assoc := fun x y z => Subtype.ext (mul_assoc x.val y.val z.val)
    one_mul := fun x => Subtype.ext (unitL x)
    mul_one := fun x => Subtype.ext (unitR x)
    zero_mul := fun x => Subtype.ext (zero_mul x.val)
    mul_zero := fun x => Subtype.ext (mul_zero x.val)
    left_distrib := fun x y z => Subtype.ext (mul_add x.val y.val z.val)
    right_distrib := fun x y z => Subtype.ext (add_mul x.val y.val z.val)
  }
  let _ : StarRing C := {
    star := fun x => ⟨star x.val, by
      simpa only [star_mul, hs, ← mul_assoc] using congrArg star x.property⟩
    star_involutive := fun x => Subtype.ext (star_star x.val)
    star_mul := fun x y => Subtype.ext (star_mul x.val y.val)
    star_add := fun x y => Subtype.ext (star_add x.val y.val)
  }
  refine ⟨inferInstance, inferInstance, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ => rfl, fun x => ⟨unitL x, unitR x⟩, ?_⟩
  intro N hN hn
  let S : Subring C := {
    carrier := {x | x.val ∈ N}
    zero_mem' := N.zero_mem
    one_mem' := hn
    add_mem' := fun hx hy => N.add_mem hx hy
    neg_mem' := fun hx => N.neg_mem hx
    mul_mem' := fun hx hy => N.mul_mem hx hy
  }
  exact ⟨S, fun _ => Iff.rfl, fun x hx => hN x.val hx⟩
