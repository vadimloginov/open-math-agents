import OMAStatements.S_mo_268524
import Mathlib

-- Problem: mo-268524
-- Upstream: https://mathoverflow.net/questions/268524
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_268524

namespace OMA.Aux_mo_268524

lemma effective {d : Bidegree} (h : hasSection d) : 0 ≤ d := by
  obtain ⟨p, hp, hw⟩ := h
  obtain ⟨m, hm⟩ : ∃ m, MvPolynomial.coeff m p ≠ 0 := by
    by_contra! hzero
    apply hp
    ext m
    simp [hzero]
  rw [← hw hm, Finsupp.weight_apply, Finsupp.sum]
  apply Finset.sum_nonneg
  intro i _
  apply nsmul_nonneg
  cases i <;> constructor <;> norm_num [weight]

end OMA.Aux_mo_268524

open OMA.Aux_mo_268524

theorem OMA.solution : type_of% @OMA.S_mo_268524.main := by
  refine ⟨(1, 0), (0, 1), ?_, ?_⟩
  · intro D h n hn hs
    have H := effective hs
    have hn' : (0 : ℤ) < n := by exact_mod_cast hn
    rcases h with ha | hb
    · have h₁ := (effective ha).2
      have h₂ := H.2
      simp only [Prod.snd_zero, Prod.snd_sub,
        nsmul_eq_mul, Nat.cast_ofNat] at h₁ h₂
      exact (mul_neg_of_pos_of_neg hn' (by omega : 2 * D.2 - (0 + 1) < 0)).not_ge h₂
    · have h₁ := (effective hb).1
      have h₂ := H.1
      simp only [Prod.fst_zero, Prod.fst_sub,
        nsmul_eq_mul, Nat.cast_ofNat] at h₁ h₂
      exact (mul_neg_of_pos_of_neg hn' (by omega : 2 * D.1 - (1 + 0) < 0)).not_ge h₂
  · intro h
    have hs : hasSection ((1, 0) - (1, 0) : Bidegree) := by
      rw [sub_self]
      exact ⟨1, one_ne_zero, MvPolynomial.isWeightedHomogeneous_one ℂ weight⟩
    have bad := h (1, 0) (Or.inl hs)
    norm_num [degree] at bad
