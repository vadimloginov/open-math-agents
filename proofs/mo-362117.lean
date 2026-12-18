import OMAStatements.S_mo_362117
import Mathlib

-- Problem: mo-362117
-- Upstream: https://mathoverflow.net/questions/362117
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_362117.main := by
  have hd : ∀ w : ℂ, deriv OMA.S_mo_362117.cover w = 2 * w := by
    intro w
    have : OMA.S_mo_362117.cover = fun w : ℂ => w ^ 2 := rfl
    rw [this]; simp
  have hbr : ∀ z : ℂ, OMA.S_mo_362117.branch z ↔ z = 0 := by
    intro z
    unfold OMA.S_mo_362117.branch
    simp only [hd, OMA.S_mo_362117.cover]
    constructor
    · rintro ⟨w, h1, h2⟩
      have : w = 0 := by simpa using h2
      subst this; simp at h1; exact h1.symm
    · rintro rfl; exact ⟨0, by simp, by simp⟩
  refine ⟨?_, hbr, ?_, ?_⟩
  · intro w t
    simp only [OMA.S_mo_362117.cover]
    exact sq_eq_sq_iff_eq_or_eq_neg
  · intro r hr
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro w h
      simp only [OMA.S_mo_362117.gen]
      field_simp
    · intro w
      simp only [OMA.S_mo_362117.gen, OMA.S_mo_362117.constantTerm, OMA.S_mo_362117.cover]
      ring
    · intro A B h
      simp only [OMA.S_mo_362117.gen, OMA.S_mo_362117.cover] at h
      have key : ∀ w : ℂ, B.eval (w ^ 2) = 0 ∧
          (A * r * Polynomial.X).eval (w ^ 2) * w = 0 := by
        intro w
        have h1 := h w
        have h2 := h (-w)
        simp only [neg_sq] at h2
        simp only [Polynomial.eval_mul, Polynomial.eval_X]
        constructor
        · linear_combination (h1 + h2) / 2
        · linear_combination (w ^ 2 * (h1 - h2)) / 2
      have hsq : ∀ z : ℂ, ∃ w : ℂ, w ^ 2 = z := fun z =>
        IsAlgClosed.exists_pow_nat_eq z (by norm_num)
      have hB : B = 0 := by
        apply Polynomial.funext
        intro z
        obtain ⟨w, rfl⟩ := hsq z
        simpa using (key w).1
      have hAX : A * r * Polynomial.X = 0 := by
        apply Polynomial.funext
        intro z
        obtain ⟨w, rfl⟩ := hsq z
        by_cases hw : w = 0
        · subst hw; simp
        · simpa [hw] using (key w).2
      refine ⟨?_, hB⟩
      simpa [hr, Polynomial.X_ne_zero] using hAX
    · intro z
      rw [hbr]
      simp only [OMA.S_mo_362117.disc, OMA.S_mo_362117.constantTerm]
      constructor
      · intro h
        have : z * r.eval z ^ 2 = 0 := by linear_combination h / 4
        rcases mul_eq_zero.mp this with h | h
        · exact Or.inl h
        · exact Or.inr (pow_eq_zero_iff (by norm_num) |>.mp h)
      · rintro (h | h) <;> simp [h]
  · refine ⟨Polynomial.X_sub_C_ne_zero 1, ?_, ?_⟩
    · simp [OMA.S_mo_362117.disc, OMA.S_mo_362117.constantTerm]
    · rw [hbr]; norm_num
