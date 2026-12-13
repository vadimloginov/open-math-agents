import OMAStatements.S_mo_422294
import Mathlib

-- Problem: mo-422294
-- Upstream: https://mathoverflow.net/questions/422294
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_422294.main := by
  constructor
  · intro V E u v hu hv hu' hv'
    have h (x : ℝ) : HasDerivAt (OMA.S_mo_422294.wronskian u v) 0 x := by
      convert ((hu x).hasDerivAt.mul (hv' x)).sub
        ((hu' x).mul (hv x).hasDerivAt) using 1 <;> try rfl
      ring
    exact is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt) (fun x => (h x).deriv)
  intro V E hE hV a b R T f g
  have ha : 0 < a := Real.sqrt_pos.2 hE
  have hb : 0 < b := Real.sqrt_pos.2 (sub_pos.2 hV)
  have hs := add_pos ha hb
  have h₁ : (a : ℂ) ^ 2 = E := by exact_mod_cast Real.sq_sqrt hE.le
  have h₂ : (b : ℂ) ^ 2 = (E : ℂ) - V := by
    exact_mod_cast Real.sq_sqrt (sub_nonneg.2 hV.le)
  let A := Complex.I * (a : ℂ)
  let B := Complex.I * (b : ℂ)
  have hA : A ^ 2 = -(E : ℂ) := by simp [A, mul_pow, Complex.I_sq, h₁]
  have hB : B ^ 2 = (V : ℂ) - E := by
    simp [B, mul_pow, Complex.I_sq, h₂]
  have wave (c : ℂ) (x : ℝ) :
      HasDerivAt (fun y : ℝ => Complex.exp (c * y)) (Complex.exp (c * x) * c) x := by
    simpa using (((hasDerivAt_id' (x : ℂ)).const_mul c).cexp.comp_ofReal (z := x))
  have back (x : ℝ) :
      HasDerivAt (fun y : ℝ => Complex.exp (-(A * y))) (Complex.exp (-(A * x)) * -A) x := by
    simpa only [neg_mul] using wave (-A) x
  have df : deriv f = fun x : ℝ =>
      Complex.exp (A * x) * A + R * (Complex.exp (-(A * x)) * -A) :=
    funext fun x => ((wave A x).add ((back x).const_mul (R : ℂ))).deriv
  have dg : deriv g = fun x : ℝ => T * (Complex.exp (B * x) * B) :=
    funext fun x => ((wave B x).const_mul (T : ℂ)).deriv
  have val : 1 + R = T := by unfold R T; field_simp; ring
  have slope : a - R * a = T * b := by unfold R T; field_simp; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [df, ← hA]
    convert ((wave A x).mul_const A).add (((back x).mul_const (-A)).const_mul (R : ℂ)) using 1 <;> try rfl
    unfold f A
    ring
  · intro x
    rw [dg, ← hB]
    convert (((wave B x).mul_const B).const_mul (T : ℂ)) using 1 <;> try rfl
    unfold g B
    ring
  · simp [f, g]
    exact_mod_cast val
  · rw [df, dg]
    simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul]
    have eq : (a : ℂ) - R * (a : ℂ) = T * (b : ℂ) := by exact_mod_cast slope
    unfold A B
    linear_combination Complex.I * eq
  · unfold R T
    field_simp
    ring
