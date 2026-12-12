import OMAStatements.S_mo_212081
import Mathlib

-- Problem: mo-212081
-- Upstream: https://mathoverflow.net/questions/212081
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open TrivSqZeroExt OMA.S_mo_212081 in
theorem OMA.solution : type_of% @OMA.S_mo_212081.main := by
  intro R M _ _ _ _ _
  let a : fiberProd R M →+* TrivSqZeroExt R M :=
    { toFun := fun p => (fst p.val.1, snd p.val.1 + snd p.val.2)
      map_zero' := TrivSqZeroExt.ext rfl (zero_add (0 : M))
      map_one' := TrivSqZeroExt.ext rfl (zero_add (0 : M))
      map_add' := by
        intro p q
        exact TrivSqZeroExt.ext rfl (add_add_add_comm (snd p.val.1) (snd q.val.1)
          (snd p.val.2) (snd q.val.2))
      map_mul' := by
        intro p q
        refine TrivSqZeroExt.ext rfl ?_
        have hp : fst p.val.1 = fst p.val.2 := p.property
        have hq : fst q.val.1 = fst q.val.2 := q.property
        change snd (p.val.1 * q.val.1) + snd (p.val.2 * q.val.2) = _
        change _ = fst p.val.1 • (snd q.val.1 + snd q.val.2) + MulOpposite.op (fst q.val.1) • (snd p.val.1 + snd p.val.2)
        simp only [snd_mul, hp, hq, smul_add]
        abel }
  let n : TrivSqZeroExt R M →+* TrivSqZeroExt R M :=
    { toFun := fun x => (fst x, -snd x)
      map_zero' := TrivSqZeroExt.ext rfl (neg_zero (G := M))
      map_one' := TrivSqZeroExt.ext rfl (neg_zero (G := M))
      map_add' := by
        intro x y
        exact TrivSqZeroExt.ext rfl (neg_add (snd x) (snd y))
      map_mul' := by
        intro x y
        refine TrivSqZeroExt.ext rfl ?_
        change -snd (x * y) = fst x • (-snd y) + MulOpposite.op (fst y) • (-snd x)
        simp only [snd_mul, smul_neg, neg_add] }
  exact ⟨a, n, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩,
    fun x => TrivSqZeroExt.ext rfl (add_zero (snd x)),
    fun x _ => TrivSqZeroExt.ext rfl (add_neg_cancel (snd x)),
    fun x y h => TrivSqZeroExt.ext h (add_comm (snd x) (snd y))⟩
