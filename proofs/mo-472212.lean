import OMAStatements.S_mo_472212
import Mathlib

-- Problem: mo-472212
-- Upstream: https://mathoverflow.net/questions/472212
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_472212.main := by
  intro G _ H
  let N := Subgroup.normalizer (H : Set G)
  let : (H.subgroupOf N).Normal := Subgroup.normal_in_normalizer
  let A := OMA.S_mo_472212.equivAut G H
  let q : G → G ⧸ H := QuotientGroup.mk
  have act (g x : G) : g • q x = q (g * x) := rfl
  have equiv (a : A) (g : G) (x : G ⧸ H) :
      a.val (g • x) = g • a.val x := a.property g x
  have uniq (a b : A) (h : a.val (q 1) = b.val (q 1)) : a = b := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    have e : q g = g • q 1 := by rw [act, mul_one]
    change a.val (q g) = b.val (q g)
    rw [e, equiv, equiv, h]
  let R (n : N) : Equiv.Perm (G ⧸ H) :=
    MulAction.toPerm (⟨MulOpposite.op (n.val⁻¹), N.inv_mem n.property⟩ : N.op)
  have rule (n : N) (x : G) : R n (q x) = q (x * n.val⁻¹) := rfl
  have comm (n : N) : R n ∈ A := by
    intro g x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    change R n (g • q y) = g • R n (q y)
    rw [act, rule, rule, act, mul_assoc]
  let f : N →* A :=
    { toFun := fun n => ⟨R n, comm n⟩
      map_one' := by
        apply uniq
        change R 1 (q 1) = q 1
        rw [rule, Subgroup.coe_one, inv_one, mul_one]
      map_mul' := by
        intro n m
        apply uniq
        change R (n * m) (q 1) = R n (R m (q 1))
        rw [rule, rule, rule, Subgroup.coe_mul, mul_inv_rev, mul_assoc] }
  have base (n : N) : (f n).val (q 1) = q n.val⁻¹ := by
    change R n (q 1) = _
    rw [rule, one_mul]
  have ker : f.ker = H.subgroupOf N := by
    ext n
    change f n = 1 ↔ n.val ∈ H
    have e : q 1 = q n.val⁻¹ ↔ n.val ∈ H := by
      unfold q
      rw [QuotientGroup.eq, inv_one, one_mul, Subgroup.inv_mem_iff]
    constructor
    · intro h
      apply e.mp
      rw [← base, h]
      rfl
    · intro h
      apply uniq
      rw [base]
      exact (e.mpr h).symm
  have surj : Function.Surjective f := by
    intro a
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (a.val (q 1))
    change q x = a.val (q 1) at hx
    have hn : x ∈ N := by
      apply Subgroup.mem_normalizer_iff''.mpr
      intro g
      have fix (y : G) : q y = g • q y ↔ y⁻¹ * g * y ∈ H := by
        rw [act, mul_assoc]
        exact QuotientGroup.eq
      rw [← fix x, hx, ← equiv, a.val.injective.eq_iff, fix]
      simp
    refine ⟨(⟨x, hn⟩ : N)⁻¹, uniq _ _ ?_⟩
    rw [base, Subgroup.coe_inv, inv_inv]
    exact hx
  exact ⟨(QuotientGroup.quotientKerEquivOfSurjective f surj).symm.trans
    (QuotientGroup.quotientMulEquivOfEq ker)⟩
