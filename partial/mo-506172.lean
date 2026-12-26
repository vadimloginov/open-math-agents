import OMAStatements.S_mo_506172
import Mathlib

-- ID: mo-506172
-- UTC: 2026-12-26T10:42:17Z
-- SHA: 0b0048b81653eaed7ab6d4b6b14954a88fae61ad
-- Model: GPT-6
-- The winder realizes the exponential when the indicated two real-coordinate
-- constructions are available. General polynomial roots remain unresolved.
open OMA.S_mo_506172 Complex
open Constructible

theorem OMA.partial_1 (t : ℝ) (h : Constructible (1 + (t : ℂ) * I))
    (g : Constructible (1 + (t : ℂ)^2)) :
    Constructible (exp ((t : ℂ) * I)) := by
  by_cases ht : t = 0
  · simpa [ht] using Constructible.one
  let r : ℂ := 1 + (t : ℂ) * I
  let d : ℂ := 1 + (t : ℂ)^2
  let u := exp ((t : ℂ) * I)
  have hr : (0 : ℂ) ≠ r := by
    intro e
    simpa [r] using congrArg Complex.re e
  have hd : (0 : ℂ) ≠ d := by
    unfold d
    exact_mod_cast (show (0 : ℝ) ≠ 1 + t^2 by positivity)
  have hu : ‖u‖ = 1 := norm_exp_ofReal_mul_I t
  have hw : Constructible (d*u) := by
    apply inter zero h zero g hr hd (Or.inr (Or.inr rfl) : IsDrawn 0 r (winderCurve 0 r))
      (Or.inr (Or.inl rfl) : IsDrawn 0 d (circleThrough 0 d))
    · intro e
      have m : r ∈ winderCurve 0 r := ⟨0, by simp⟩
      rw [e] at m
      have v := congrArg (fun x : ℝ => x^2) (show dist r 0 = dist d 0 from m)
      simp only [dist_zero_right, Complex.sq_norm, normSq_apply] at v
      simp [r,d,pow_two] at v
      nlinarith [sq_pos_of_ne_zero ht, sq_nonneg (t*t)]
    · refine ⟨t, ?_⟩
      unfold d r u
      linear_combination ((t:ℂ)^2 * exp ((t:ℂ)*I)) * Complex.I_sq
    · simp [circleThrough, hu]
  apply inter zero hw zero one (Ne.symm (mul_ne_zero hd.symm (exp_ne_zero _))) zero_ne_one
    (Or.inl rfl : IsDrawn 0 (d*u) (lineThrough 0 (d*u)))
    (Or.inr (Or.inl rfl) : IsDrawn 0 1 (circleThrough 0 1))
  · intro e
    have m : (0 : ℂ) ∈ lineThrough 0 (d*u) := ⟨0, by simp⟩
    rw [e] at m
    simp [circleThrough] at m
  · refine ⟨(1+t^2)⁻¹, ?_⟩
    push_cast
    change u = 0 + d⁻¹ * (d*u - 0)
    simp [hd.symm]
  · simpa [circleThrough] using hu

#print axioms OMA.partial_1
