import OMAStatements.S_mo_71455
import Mathlib

-- Problem: mo-71455
-- Upstream: https://mathoverflow.net/questions/71455
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_71455

lemma second (f g : ℝ → ℝ) (a x : ℝ)
    (hf : ∀ t, HasDerivAt f (-2 * t) t)
    (hg : ∀ t, HasDerivAt g (2 * (t - a)) t) (hx : g x ≠ 0) :
    deriv (fun s => deriv (fun t => f t / g t) s) x =
      ((-2 * g x - f x * 2) * g x -
        2 * (-2 * x * g x - f x * (2 * (x - a))) * (2 * (x - a))) / g x ^ 3 := by
  have h₁ : HasDerivAt (fun t : ℝ => -2 * t) (-2) x := by
    simpa using (hasDerivAt_id' x).const_mul (-2 : ℝ)
  have h₂ : HasDerivAt (fun t : ℝ => 2 * (t - a)) 2 x := by
    simpa using ((hasDerivAt_id' x).sub_const a).const_mul (2 : ℝ)
  have h := ((h₁.mul (hg x)).sub ((hf x).mul h₂)).div ((hg x).pow 2) (pow_ne_zero 2 hx)
  have he : (fun s => deriv (fun t => f t / g t) s) =ᶠ[nhds x]
      (fun t => (-2 * t * g t - f t * (2 * (t - a))) / g t ^ 2) := by
    filter_upwards [(hg x).continuousAt.eventually_ne hx] with t ht
    exact ((hf t).div (hg t) ht).deriv
  rw [he.deriv_eq]
  refine h.deriv.trans ?_
  norm_num
  field_simp
  ring

end OMA.Aux_mo_71455

theorem OMA.solution : type_of% @OMA.S_mo_71455.main := by
  constructor
  · intro a b x y hab hxy
    have hd : (x - a) ^ 2 + (y - b) ^ 2 ≠ 0 := by
      intro h
      apply hxy
      exact Prod.ext (by nlinarith [sq_nonneg (y - b)]) (by nlinarith [sq_nonneg (x - a)])
    unfold OMA.S_mo_71455.poissonKernel
    rw [OMA.Aux_mo_71455.second (fun t => 1 - t ^ 2 - y ^ 2)
      (fun t => (t - a) ^ 2 + (y - b) ^ 2) a x
      (fun t => by simpa [neg_mul] using (((hasDerivAt_id' t).pow 2).const_sub 1).sub_const (y ^ 2))
      (fun t => by simpa using (((hasDerivAt_id' t).sub_const a).pow 2).add_const ((y - b) ^ 2)) hd,
      OMA.Aux_mo_71455.second (fun t => 1 - x ^ 2 - t ^ 2)
      (fun t => (x - a) ^ 2 + (t - b) ^ 2) b y
      (fun t => by simpa [neg_mul] using ((hasDerivAt_id' t).pow 2).const_sub (1 - x ^ 2))
      (fun t => by simpa using (((hasDerivAt_id' t).sub_const b).pow 2).const_add ((x - a) ^ 2)) hd]
    rw [← hab, ← add_div]
    apply div_eq_zero_iff.mpr
    left
    ring
  · intro w u hw hu
    have h : u * star u = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
      simp
    have he : 1 - star w * u = u * star (u - w) := by
      rw [star_sub, mul_sub, h, mul_comm u (star w)]
    have hn : u - w ≠ 0 := by
      intro e
      rw [← sub_eq_zero.mp e, hu] at hw
      exact lt_irrefl _ hw
    rw [norm_div, he, norm_mul, norm_star, hu, one_mul, div_self (norm_ne_zero_iff.mpr hn)]
