import OMAStatements.S_mo_39888
import Mathlib

-- Problem: mo-39888
-- Upstream: https://mathoverflow.net/questions/39888
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_39888
open Complex

lemma second (L : ℂ →L[ℝ] ℝ) (n : ℕ) (f : ℝ → ℂ) (a : ℂ)
    (h : ∀ t, HasDerivAt f a t) (x : ℝ) :
    deriv (fun t => deriv (fun s => L (f s ^ n)) t) x =
      L ((n : ℂ) * (((↑(n - 1 : ℕ) : ℂ) * f x ^ (n - 1 - 1) * a)) * a) := by
  have d (t : ℝ) : deriv (fun s => L (f s ^ n)) t =
      L ((n : ℂ) * f t ^ (n - 1) * a) :=
    (L.hasFDerivAt.comp_hasDerivAt t ((h t).pow n)).deriv
  simp only [d]
  exact (L.hasFDerivAt.comp_hasDerivAt x
    ((((h x).pow (n - 1)).const_mul (n : ℂ)).mul_const a)).deriv

lemma lap (L : ℂ →L[ℝ] ℝ) (n : ℕ) (x y : ℝ) :
    deriv (fun t => deriv (fun s : ℝ => L (((s : ℂ) + y * I) ^ n)) t) x +
    deriv (fun t => deriv (fun s : ℝ => L (((x : ℂ) + s * I) ^ n)) t) y = 0 := by
  have castD (t : ℝ) : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    simpa using (hasDerivAt_id' t).ofReal_comp
  rw [second L n (fun s : ℝ => (s : ℂ) + y * I) 1
        (fun t => (castD t).add_const _),
      second L n (fun s : ℝ => (x : ℂ) + s * I) (1 * I)
        (fun t => ((castD t).mul_const I).const_add _), ← map_add]
  simp only [one_mul, mul_one, mul_assoc, I_mul_I, mul_neg, add_neg_cancel, map_zero]

end OMA.Aux_mo_39888

theorem OMA.solution : type_of% @OMA.S_mo_39888.main := by
  intro n
  have scale (t x y : ℝ) :
      (((↑(t * x) : ℂ) + ↑(t * y) * Complex.I) ^ n) =
      (↑(t ^ n) : ℂ) * ((x : ℂ) + y * Complex.I) ^ n := by
    rw [Complex.ofReal_mul, Complex.ofReal_mul, mul_assoc, ← mul_add, mul_pow,
      Complex.ofReal_pow]
  refine ⟨?_, ?_, OMA.Aux_mo_39888.lap Complex.reCLM n,
    OMA.Aux_mo_39888.lap Complex.imCLM n⟩
  · intro t x y
    unfold OMA.S_mo_39888.harmRe
    rw [scale, Complex.re_ofReal_mul]
  · intro t x y
    unfold OMA.S_mo_39888.harmIm
    rw [scale, Complex.im_ofReal_mul]
