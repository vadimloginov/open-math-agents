import OMAStatements.S_mo_413170
import Mathlib

-- Problem: mo-413170
-- Upstream: https://mathoverflow.net/questions/413170
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_413170

noncomputable def q (a b c x : ℝ) := a + x * b + x ^ 2 * c

lemma dq (a b c x : ℝ) : HasDerivAt (q a b c) (b + 2 * x * c) x := by
  unfold q
  simpa [Pi.add_def] using (((hasDerivAt_id' x).mul_const b).const_add a).add
    (((hasDerivAt_id' x).pow 2).mul_const c)

lemma second (a b c : ℝ) (ha : a ≠ 0) :
    deriv (deriv (fun x => Real.log (q a b c x))) 0 =
      (2 * c * a - b ^ 2) / a ^ 2 := by
  have hn : q a b c 0 ≠ 0 := by simpa [q]
  have he : deriv (fun x => Real.log (q a b c x)) =ᶠ[nhds (0 : ℝ)]
      ((fun x => b + 2 * x * c) / q a b c) := by
    filter_upwards [(dq a b c 0).continuousAt.eventually_ne hn] with x hx
    exact ((dq a b c x).log hx).deriv
  rw [he.deriv_eq]
  have hd := ((((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const c).const_add b).div
    (dq a b c 0) hn
  simpa [q, sq] using hd.deriv

lemma mixed (a b c r : ℝ) (ha : a ≠ 0) :
    deriv (fun u => deriv (fun x => Real.log (q a b c x + u ^ 2 * r)) 0) 0 = 0 := by
  have hn : q a 0 r 0 ≠ 0 := by simpa [q]
  have he : (fun u => deriv (fun x => Real.log (q a b c x + u ^ 2 * r)) 0)
      =ᶠ[nhds (0 : ℝ)] ((fun _ => b) / q a 0 r) := by
    filter_upwards [(dq a 0 r 0).continuousAt.eventually_ne hn] with u hu
    have hu' : q a b c 0 + u ^ 2 * r ≠ 0 := by simpa [q] using hu
    simpa [q] using (((dq a b c 0).add_const (u ^ 2 * r)).log hu').deriv
  rw [he.deriv_eq]
  simpa [q] using ((hasDerivAt_const (0 : ℝ) b).div (dq a 0 r 0) hn).deriv

open OMA.S_mo_413170

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

lemma diag (a x : V) :
    fubiniStudyForm a x x =
      (((‖x‖ ^ 2 * ‖a‖ ^ 2 - ‖inner ℂ a x‖ ^ 2) / ‖a‖ ^ 4 : ℝ) : ℂ) := by
  unfold fubiniStudyForm
  rw [inner_self_eq_norm_sq_to_K, ← inner_conj_symm x a, Complex.conj_mul']
  push_cast
  rfl

lemma expandNorm (a x : V) (t : ℝ) :
    ‖a + (t : ℂ) • x‖ ^ 2 = q (‖a‖ ^ 2) (2 * (inner ℂ a x).re) (‖x‖ ^ 2) t := by
  rw [norm_add_sq (𝕜 := ℂ), inner_smul_right, norm_smul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  simp [q]
  ring

end OMA.Aux_mo_413170

open OMA.S_mo_413170 OMA.Aux_mo_413170

theorem OMA.solution : type_of% @OMA.S_mo_413170.main := by
  intro V _ _ a ha
  have hp := norm_pos_iff.mpr ha
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    simp [fubiniStudyForm, inner_conj_symm, mul_comm]
  · intro c hc x y
    have hn : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hc
    have hs (u v : V) : inner ℂ (c • u) (c • v) =
        (‖c‖ : ℂ) ^ 2 * inner ℂ u v := by
      rw [inner_smul_left, inner_smul_right, ← mul_assoc, ← Complex.conj_mul']
    simp only [fubiniStudyForm, hs, norm_smul, Complex.ofReal_pow, Complex.ofReal_mul]
    field_simp
  · intro c x
    have hs : inner ℂ a a = (‖a‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K a
    simp only [fubiniStudyForm, inner_smul_left, inner_smul_right, hs, Complex.ofReal_pow]
    constructor <;> ring
  · intro x
    rw [diag, Complex.ofReal_im, Complex.ofReal_re]
    refine ⟨rfl, div_nonneg (sub_nonneg.mpr ?_) (by positivity), ?_⟩
    · simpa [mul_pow, mul_comm] using
        pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) a x) 2
    · intro h hx
      rw [h, norm_zero, zero_pow (by decide), sub_zero]
      positivity
  · intro x r
    have hn : ‖a‖ ^ 2 ≠ 0 := by positivity
    simp only [mul_smul, expandNorm]
    refine ⟨?_, ?_, mixed _ _ _ _ hn⟩
    · rw [second _ _ _ hn, second _ _ _ hn, diag, Complex.ofReal_re,
        inner_smul_right, norm_smul, Complex.norm_I, one_mul, Complex.I_mul_re,
        Complex.sq_norm, Complex.normSq_apply]
      field_simp
      ring
    · have h := second _ 0 r hn
      simp only [q, mul_zero, add_zero] at h
      rw [h]
      field_simp
      ring
