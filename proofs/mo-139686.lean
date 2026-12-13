import OMAStatements.S_mo_139686
import Mathlib

-- Problem: mo-139686
-- Upstream: https://mathoverflow.net/questions/139686
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_139686.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ _ F hF I
    constructor
    · intro a ha x
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (Submodule.comap I.subtype (I ^ 2)) x
      rw [← map_smul]
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      change a * (y : R) ∈ I ^ 2
      rw [sq]
      exact Ideal.mul_mem_mul ha y.property
    · let e : R ≃ₗ[R] I := LinearEquiv.toSpanNonzeroSingleton R R F hF
      refine ⟨Submodule.Quotient.equiv I (Submodule.comap I.subtype (I ^ 2)) e ?_⟩
      ext y
      obtain ⟨r, rfl⟩ := e.surjective y
      rw [Submodule.mem_map_equiv, e.symm_apply_apply]
      change r ∈ Ideal.span {F} ↔ r * F ∈ (Ideal.span {F}) ^ 2
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, Ideal.mem_span_singleton,
        sq, mul_comm r F, mul_dvd_mul_iff_left hF]
  · intro R _ _ f Fi Fj u gi gj k hj hi h₁ h₂
    apply mul_left_cancel₀ (pow_ne_zero k hj)
    rw [← h₂, h₁, hi, mul_pow]
    ac_rfl
  · intro k c _ h
    by_contra! hc
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (by simp) hc)) h
