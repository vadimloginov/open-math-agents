import OMAStatements.S_mo_199039
import Mathlib

-- Problem: mo-199039
-- Upstream: https://mathoverflow.net/questions/199039
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open MeasureTheory
open scoped BigOperators


theorem OMA.solution : type_of% @OMA.S_mo_199039.main := by
  intro E _ _ _ P _ hm
  let p := fun (x : E) (u : E →ₗ[ℝ] ℝ) => Complex.exp (Complex.I * (u x : ℂ))
  have hb (x : E) : ∀ᵐ u ∂P, ‖p x u‖ ≤ 1 := by
    exact Filter.Eventually.of_forall fun u => by
      unfold p
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hi (x : E) : Integrable (p x) P := by
    apply (integrable_const (1 : ℝ)).mono' _ (hb x)
    exact (show Continuous (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ))) by
      fun_prop).comp_aestronglyMeasurable (hm x)
  have hn (x : E) (u : E →ₗ[ℝ] ℝ) : p (-x) u = star (p x u) := by
    simp [p, ← Complex.exp_conj]
  unfold OMA.S_mo_199039.charFunc
  refine ⟨by simp, fun x => ?_, fun x => ?_, ?_⟩
  · simpa using norm_integral_le_of_norm_le_const (hb x)
  · change (∫ u, p (-x) u ∂P) = star (∫ u, p x u ∂P)
    simp_rw [hn, Complex.star_def]
    exact integral_conj
  intro n c f
  let a := fun j k => fun u => c j * star (c k) * p (f j - f k) u
  have ha (j k) : Integrable (a j k) P := (hi _).const_mul _
  have hr (j) : Integrable (fun u => ∑ k, a j k u) P :=
    integrable_finsetSum _ fun k _ => ha j k
  have ht := integrable_finsetSum Finset.univ fun j _ => hr j
  have he : (∫ u, ∑ j, ∑ k, a j k u ∂P) =
      ∑ j, ∑ k, c j * star (c k) * (∫ u, p (f j - f k) u ∂P) := by
    rw [integral_finsetSum _ (fun j _ => hr j)]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_finsetSum _ (fun k _ => ha j k)]
    exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
  rw [← he]
  change 0 ≤ RCLike.re (∫ u, ∑ j, ∑ k, a j k u ∂P)
  rw [← integral_re ht]
  apply integral_nonneg
  intro u
  let z := ∑ j, c j * p (f j) u
  have hs : (∑ j, ∑ k, a j k u) = z * star z := by
    unfold z
    rw [star_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hd : p (f j - f k) u = p (f j) u * p (-f k) u := by
      simp only [p, sub_eq_add_neg, map_add, Complex.ofReal_add, mul_add, Complex.exp_add]
    unfold a
    rw [hd, hn, star_mul]
    ring
  change 0 ≤ (∑ j, ∑ k, a j k u).re
  rw [hs, Complex.star_def, Complex.mul_conj]
  exact Complex.normSq_nonneg z
