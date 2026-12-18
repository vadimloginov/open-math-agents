import OMAStatements.S_mo_46346
import Mathlib

-- Problem: mo-46346
-- Upstream: https://mathoverflow.net/questions/46346
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_46346.main := by
  intro K A _ _ _ _ n b
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  have key : ∀ x : Fin n → K, ∀ k,
      b.equivFun ((b.equivFun.symm x) * (b.equivFun.symm x)) k
        = ∑ i, ∑ j, x i * x j * b.equivFun (b i * b j) k := by
    intro x k
    rw [Module.Basis.equivFun_symm_apply, Finset.sum_mul_sum]
    simp only [smul_mul_smul, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  constructor
  · intro h x hx
    have h2 : (b.equivFun.symm x) * (b.equivFun.symm x) = 0 := by
      apply b.equivFun.injective
      funext k
      rw [key, hx k, map_zero]
      rfl
    have h3 : b.equivFun.symm x = 0 :=
      (isReduced_iff_pow_one_lt 2 one_lt_two).1 inferInstance _ (by rw [pow_two]; exact h2)
    have h4 := congrArg b.equivFun h3
    rwa [b.equivFun.apply_symm_apply, map_zero] at h4
  · intro h
    have : IsReduced A := by
      rw [isReduced_iff_pow_one_lt 2 one_lt_two]
      intro y hy
      have e := h (b.equivFun y) (fun k => by
        rw [← key, b.equivFun.symm_apply_apply, ← pow_two, hy, map_zero]; rfl)
      simpa using congrArg b.equivFun.symm e
    exact IsArtinianRing.isSemisimpleRing_of_isReduced A
