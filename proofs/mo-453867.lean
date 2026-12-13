import OMAStatements.S_mo_453867
import Mathlib

-- Problem: mo-453867
-- Upstream: https://mathoverflow.net/questions/453867
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Real OMA.S_mo_453867

theorem OMA.solution : type_of% @OMA.S_mo_453867.main := by
  constructor
  · intro L lam x hL hlam hlt hx hxL k gL gR dL dR
    have hk : 0 < k := Real.sqrt_pos.2 hlam
    have hsq : k ^ 2 = lam := Real.sq_sqrt hlam.le
    have hb : k * L < π := (lt_div_iff₀ hL).mp
      ((Real.sqrt_lt (by positivity) (by positivity)).2 hlt)
    have hs := Real.sin_pos_of_pos_of_lt_pi (mul_pos hk hL) hb
    have a (y : ℝ) : HasDerivAt (fun t => k * t) k y := by
      simpa using (hasDerivAt_id' y).const_mul k
    have b (y : ℝ) : HasDerivAt (fun t => k * (L - t)) (-k) y := by
      simpa using ((hasDerivAt_id' y).const_sub L).const_mul k
    refine ⟨?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp [green1D, min_eq_right hx.le]
    · simp [green1D, max_eq_right hxL.le]
    · intro y hy
      simp only [green1D, min_eq_right hy, max_eq_left hy, gL, k]
    · intro y hy
      simp only [green1D, min_eq_left hy, max_eq_right hy, gR, k]
    · intro y
      convert (((a y).sin.mul_const (sin (k * (L - x)))).neg.div_const
        (k * sin (k * L))) using 1 <;> try rfl
      dsimp [dL]
      field_simp
    · intro y
      convert (((a y).cos.mul_const (sin (k * (L - x)))).neg.div_const
        (sin (k * L))) using 1 <;> try rfl
      dsimp [gL]
      rw [← hsq]
      field_simp
    · intro y
      convert (((b y).sin.const_mul (sin (k * x))).neg.div_const
        (k * sin (k * L))) using 1 <;> try rfl
      dsimp [dR]
      field_simp
    · intro y
      convert (((b y).cos.const_mul (sin (k * x))).div_const
        (sin (k * L))) using 1 <;> try rfl
      dsimp [gR]
      rw [← hsq]
      field_simp
    · dsimp [dR, dL]
      rw [← sub_div, sub_neg_eq_add, ← sin_add, show k * x + k * (L - x) = k * L by ring]
      exact div_self hs.ne'
  · rintro L x hL hx hxL ⟨g, hg⟩
    let c := π / L
    have hc : 0 < c := div_pos pi_pos hL
    have he : c * L = π := div_mul_cancel₀ _ hL.ne'
    have a (y : ℝ) : HasDerivAt (fun t => c * t) c y := by
      simpa using (hasDerivAt_id' y).const_mul c
    have h := hg (fun y => sin (c * y)) (fun y => cos (c * y) * c)
      (fun y => -(c ^ 2 * sin (c * y))) (fun y => (a y).sin)
      (by
        intro y
        convert (a y).cos.mul_const c using 1 <;> try rfl
        ring) (by simp) (by simp [he])
    change (∫ y in (0 : ℝ)..L, g y * (-(c ^ 2 * sin (c * y)) + c ^ 2 * sin (c * y))) =
      sin (c * x) at h
    simp only [neg_add_cancel, mul_zero, intervalIntegral.integral_zero] at h
    exact (sin_pos_of_pos_of_lt_pi (mul_pos hc hx)
      ((mul_lt_mul_of_pos_left hxL hc).trans_eq he)).ne' h.symm
