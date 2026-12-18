import OMAStatements.S_mo_270481
import Mathlib

-- Problem: mo-270481
-- Upstream: https://mathoverflow.net/questions/270481
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_270481.main := by
  intro K _ _ p hp _
  classical
  have hfin : ∀ A B : K[X], {x : K | B.eval (x^p) ≠ 0 ∧
        A.eval (x^p) = x * B.eval (x^p)}.Finite := by
    intro A B
    set Q : K[X] := A.comp (X ^ p) - X * B.comp (X ^ p)
    by_cases hQ : Q = 0
    · have hd : derivative Q = -(B.comp (X ^ p)) := by
        simp only [Q, derivative_sub, derivative_mul, derivative_comp, derivative_X_pow,
          CharP.cast_eq_zero, map_zero, zero_mul, mul_zero, derivative_X, one_mul, zero_add]
        ring
      have h0 : B.comp (X ^ p) = 0 := by
        rw [hQ, derivative_zero] at hd; exact neg_eq_zero.mp hd.symm
      convert Set.finite_empty
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro h
      exact absurd (by simpa using congrArg (Polynomial.eval x) h0) h
    · apply (Q.roots.toFinset.finite_toSet).subset
      intro x ⟨_, hx⟩
      simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hQ, IsRoot, Q, eval_sub,
        eval_comp, eval_mul, eval_X, eval_pow]
      rw [hx, sub_self]
  have hinf : Infinite K := IsAlgClosed.instInfinite
  refine ⟨⟨⟨frobenius_inj K p, fun y => ?_⟩, hfin, ?_⟩, ?_⟩
  · obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq y hp.out.pos
    exact ⟨z, hz⟩
  · intro n A B
    have hU : (⋃ i, {x : K | (B i).eval (x^p) ≠ 0 ∧
        (A i).eval (x^p) = x * (B i).eval (x^p)}).Finite := Set.finite_iUnion fun i => hfin _ _
    obtain ⟨x, hx⟩ := hU.infinite_compl.nonempty
    refine ⟨x, fun i => ?_⟩
    simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists, Set.mem_setOf_eq, not_and] at hx
    by_cases h : (B i).eval (x^p) = 0
    · exact Or.inl h
    · exact Or.inr (hx i h)
  · intro _
    obtain ⟨c, hc⟩ := exists_surjective_nat K
    refine ⟨c, fun a => ?_, fun s => ?_, ⟨fun _ => RatFunc.X, fun i => ?_⟩⟩
    · obtain ⟨i, hi⟩ := hc (a 0); exact ⟨i, hi.symm⟩
    · obtain ⟨y, hy⟩ := ((s.image c).finite_toSet).infinite_compl.nonempty
      refine ⟨fun _ => y, fun i hi h => hy ?_⟩
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      exact ⟨i, hi, h.symm⟩
    · intro h
      rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C] at h
      have h2 := congrArg Polynomial.natDegree (IsFractionRing.injective K[X] (RatFunc K) h)
      rw [natDegree_X, natDegree_C] at h2
      exact one_ne_zero h2
