import OMAStatements.S_mo_451266
import Mathlib

-- Problem: mo-451266
-- Upstream: https://mathoverflow.net/questions/451266
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_451266.main := by
  intro A _ _ _ _ _ _ V B hs hb
  have diag (a : A) (ha : a ∈ V) : a * a = (B a a : ℂ) • (1 : A) := by
    have h := hb a ha a ha
    rw [two_mul, Complex.ofReal_add, add_smul] at h
    exact (smul_right_injective A (show (2 : ℂ) ≠ 0 by norm_num)) (by
      simpa only [two_smul ℂ] using h)
  have norms (a : A) (ha : a ∈ V) : 0 ≤ B a a ∧ ‖a‖ ^ 2 = B a a := by
    have hn : ‖a‖ ^ 2 = |B a a| := by
      rw [sq, ← CStarRing.norm_star_mul_self, hs a ha, diag a ha, norm_smul,
        CStarRing.norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hp : 0 ≤ B a a := by
      by_contra! h
      rw [abs_of_neg h] at hn
      let z : ℂ := Complex.I * ↑‖a‖
      have hz : star z = -z := by simp [z]
      have hzz : z * z = (B a a : ℂ) := by
        dsimp [z]
        rw [mul_mul_mul_comm, Complex.I_mul_I, ← Complex.ofReal_mul, ← sq, hn]
        simp
      have he : a + z • (1 : A) = 0 := by
        apply (CStarRing.star_mul_self_eq_zero_iff _).mp
        rw [star_add, hs a ha, star_smul, hz, star_one, neg_smul, ← sub_eq_add_neg,
          sub_mul, mul_add, mul_add, diag a ha, mul_smul_comm, mul_one, smul_mul_assoc,
          one_mul, smul_mul_assoc, one_mul, smul_smul, hzz]
        abel
      have he' := congrArg star he
      rw [star_add, hs a ha, star_smul, hz, star_one, neg_smul, star_zero] at he'
      have ha0 : a = 0 := by
        apply smul_right_injective A (show (2 : ℂ) ≠ 0 by norm_num)
        dsimp only
        rw [two_smul ℂ, smul_zero]
        calc
          _ = (a + z • (1 : A)) + (a + -(z • (1 : A))) := by abel
          _ = 0 := by rw [he, he', add_zero]
      rw [ha0, norm_zero] at hn
      rw [ha0] at h
      linarith
    exact ⟨hp, hn.trans (abs_of_nonneg hp)⟩
  refine ⟨diag, fun a ha => ⟨(norms a ha).1, (norms a ha).2, ?_⟩, ?_⟩
  · rw [← (norms a ha).2]
    simp
  · intro a ha b hb'
    have hsq (x : A) (hx : x ∈ V) : (↑(‖x‖ ^ 2) : ℂ) • (1 : A) = x * x := by
      rw [(norms x hx).2, diag x hx]
    apply Complex.ofReal_injective
    apply smul_left_injective ℂ (one_ne_zero : (1 : A) ≠ 0)
    dsimp only
    rw [two_mul, two_mul, Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_add,
      Complex.ofReal_add, add_smul, add_smul, add_smul, add_smul,
      hsq _ (V.add_mem ha hb'), hsq _ (V.sub_mem ha hb'), hsq a ha, hsq b hb']
    noncomm_ring
