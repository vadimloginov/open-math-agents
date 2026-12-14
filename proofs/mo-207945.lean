import OMAStatements.S_mo_207945
import Mathlib

-- Problem: mo-207945
-- Upstream: https://mathoverflow.net/questions/207945
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_207945

theorem OMA.solution : type_of% @OMA.S_mo_207945.main := by
  intro a ha
  refine ⟨contDiff_const, ?_, ?_, ?_, ?_⟩
  · intro t
    refine ⟨⟨?_, ?_⟩, hasDerivAt_const t _⟩
    · intro x y
      simp only [generator, smul_apply, ContinuousLinearMap.id_apply,
        inner_smul_left_eq_smul, inner_smul_right_eq_smul]
    · intro x hx
      simp only [generator, smul_apply, ContinuousLinearMap.id_apply,
        inner_smul_right_eq_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      change 0 < a * RCLike.re (inner ℂ x x)
      rw [inner_self_eq_norm_sq]
      exact mul_pos ha (sq_pos_of_pos (norm_pos_iff.mpr hx))
  · simp [evolution]
  · intro t
    have h := (((hasDerivAt_id' t).const_mul (-a)).exp).smul_const
      (ContinuousLinearMap.id ℂ CircleL2)
    convert h using 1 <;> try rfl
    ext x
    simp [generator, evolution, smul_smul, mul_comm]
  · intro t _ h
    obtain ⟨C, hC⟩ := h
    have hp := Real.exp_pos (-a * t)
    obtain ⟨n, hn⟩ := exists_nat_gt (C / Real.exp (-a * t))
    let _ : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
    let e : Fin n → CircleL2 := fun i => fourierLp (T := 1) 2 (i.val : ℤ)
    have he : Orthonormal ℂ e :=
      (orthonormal_fourier (T := 1)).comp (fun i : Fin n => (i.val : ℤ))
        (by intro i j hij; exact Fin.ext (Int.ofNat_injective hij))
    apply (not_le_of_gt ((div_lt_iff₀ hp).mp hn))
    simpa only [smul_apply, ContinuousLinearMap.id_apply, RCLike.ofReal_one, one_pow,
      norm_one, Real.norm_eq_abs, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, evolution, inner_smul_right_eq_smul, inner_self_eq_norm_sq_to_K,
      he.1, norm_smul, abs_of_pos hp] using hC n e e he he
