import OMAStatements.S_mo_295303
import Mathlib

-- Problem: mo-295303
-- Upstream: https://mathoverflow.net/questions/295303
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_295303.main := by
  intro p hp
  have hprime : Prime (p : ℤ_[p]) := PadicInt.prime_p
  have hn : ¬ ∃ K : Ideal ℤ_[p], IsCompl (Ideal.span {(p : ℤ_[p])}) K := by
    rintro ⟨K, hK⟩
    have hz : K = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      have hzero : (p : ℤ_[p]) * x = 0 :=
        Submodule.disjoint_def.mp hK.disjoint _
          (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)) (K.mul_mem_left _ hx)
      exact (mul_eq_zero.mp hzero).resolve_left hprime.ne_zero
    have ht := hK.sup_eq_top
    rw [hz, sup_bot_eq] at ht
    exact hprime.not_isUnit (Ideal.span_singleton_eq_top.mp ht)
  refine ⟨hn, fun h ↦ hn ?_⟩
  exact exists_isCompl _
