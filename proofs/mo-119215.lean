import OMAStatements.S_mo_119215
import Mathlib

-- Problem: mo-119215
-- Upstream: https://mathoverflow.net/questions/119215
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_119215.main := by
  intro k _ _ n a
  constructor
  · intro h i j
    have hp : (Polynomial.X : Polynomial k) ^ a i = Polynomial.X ^ a j := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply (Set.infinite_univ.sdiff (Set.finite_singleton (0 : k))).mono
      intro t ht
      have ht0 : t ≠ 0 := ht.2
      have e := h t ht0
        (fun l => (if l = i then 1 else 0) - (if l = j then 1 else 0))
        (fun _ => 1) (by simp [Finset.sum_sub_distrib])
      simp [mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at e
      simpa using e
    simpa using congrArg Polynomial.natDegree hp
  · intro h t _ v ξ hv
    by_cases hn : Nonempty (Fin n)
    · obtain ⟨i⟩ := hn
      simp_rw [fun j => h j i, mul_assoc, ← Finset.mul_sum, hv, mul_zero]
    · have : IsEmpty (Fin n) := not_nonempty_iff.mp hn
      simp
