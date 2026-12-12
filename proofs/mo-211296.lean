import OMAStatements.S_mo_211296
import Mathlib

-- Problem: mo-211296
-- Upstream: https://mathoverflow.net/questions/211296
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_211296 Real Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_211296.main := by
  have hd (t s : ℝ) :
      dist3 (F t s) (G t s) =
        √((sin t * (1 - cos s)) ^ 2 + (sin s * (1 - cos t)) ^ 2) := by
    simp only [dist3, normSq3, F, G]
    congr 1
    ring
  refine ⟨?_, by simp [F, G], by simp [F, G], hd, ?_, ?_⟩
  · intro t s
    simp only [F, G, normSq3, mul_pow, sin_sq]
    constructor <;> ring
  · intro t s
    have bound (a b : ℝ) : |sin a * (1 - cos b)| ≤ |a| * (|b| ^ 2 / 2) := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (cos_le_one b)), sq_abs]
      apply mul_le_mul abs_sin_le_abs _ (sub_nonneg.mpr (cos_le_one b)) (abs_nonneg a)
      linarith [show 1 - b ^ 2 / 2 ≤ cos b from one_sub_sq_div_two_le_cos]
    rw [hd, abs_mul]
    refine le_trans ?_ ((add_le_add (bound t s) (bound s t)).trans_eq (by ring))
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [add_sq, sq_abs, sq_abs]
    linarith [mul_nonneg (abs_nonneg (sin t * (1 - cos s))) (abs_nonneg (sin s * (1 - cos t)))]
  · let f := fun x : ℝ => √((sinc x * sinc (x / 2) ^ 2) ^ 2 / 2)
    have hc : Continuous f := by
      unfold f
      fun_prop
    have hz : f 0 = 1 / √2 := by simp [f]
    rw [← hz]
    apply (hc.continuousWithinAt : ContinuousWithinAt f (Set.Ioi 0) 0).tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hp : 0 < x := hx
    have he : 1 - cos x = 2 * sin (x / 2) ^ 2 := by
      have h := sin_sq_eq_half_sub (x / 2)
      ring_nf at h ⊢
      linarith
    unfold f
    rw [hd, he, sinc_of_ne_zero hp.ne', sinc_of_ne_zero (show x / 2 ≠ 0 by positivity),
      ← Real.sqrt_sq (show 0 ≤ x ^ 3 by positivity), ← Real.sqrt_div (by positivity)]
    congr 1
    field_simp
    ring
