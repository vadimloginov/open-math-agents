import OMAStatements.S_mo_298910
import Mathlib

-- Problem: mo-298910
-- Upstream: https://mathoverflow.net/questions/298910
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_298910.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro f
    rw [Polynomial.coeff_zero_eq_eval_zero]
  · intro f
    have h1 : ∀ i ∈ f.support, f.coeff i = 1 := by
      intro i hi
      have := Polynomial.mem_support_iff.1 hi
      generalize f.coeff i = c at this ⊢
      fin_cases c
      · exact absurd rfl this
      · rfl
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    rw [Finset.sum_congr rfl (fun i hi => by rw [h1 i hi, one_pow, one_mul])]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact ZMod.natCast_eq_zero_iff_even
  · intro f g
    rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (ZMod 2)
      (AlgebraicClosure (ZMod 2))]
    constructor
    · rintro ⟨α, hf, hg⟩ h
      rcases h α with h | h
      · exact h hf
      · exact h hg
    · intro h
      by_contra hne
      apply h
      intro α
      by_contra hb
      exact hne ⟨α, not_or.1 hb |>.1 |> not_not.1, not_or.1 hb |>.2 |> not_not.1⟩
