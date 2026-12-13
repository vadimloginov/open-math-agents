import OMAStatements.S_mo_485609
import Mathlib

-- Problem: mo-485609
-- Upstream: https://mathoverflow.net/questions/485609
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_485609 Real

namespace OMA.Aux_mo_485609

lemma constPos (p : ℝ) : 0 < smoothConst p := by
  unfold smoothConst
  split
  · exact one_pos
  · rename_i h
    have := lt_of_not_ge h
    positivity

lemma peak {x p : ℝ} (hx : 0 < x) (hp : 0 ≤ p) :
    x ^ p * exp (-x) ≤ smoothConst p := by
  rcases hp.eq_or_lt with rfl | hp'
  · simp [smoothConst, exp_le_one_iff.mpr (neg_nonpos.mpr hx.le)]
  rw [smoothConst, if_neg hp'.not_ge, exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (exp_pos x)]
  have h : x ≤ p / exp 1 * exp (x / p) := by
    have a := add_one_le_exp (x / p - 1)
    rw [sub_add_cancel, exp_sub, div_le_iff₀ hp'] at a
    refine a.trans_eq ?_
    ring
  have b := Real.rpow_le_rpow hx.le h hp
  rwa [Real.mul_rpow (by positivity) (by positivity), ← exp_mul,
    div_mul_cancel₀ _ hp'.ne'] at b

lemma transfer {l t d a c : ℝ} (hl : 0 < l) (ht : 0 < t)
    (h : (l / t) ^ d * a ≤ c) : l ^ d * a ≤ c * t ^ d := by
  rw [Real.div_rpow hl.le ht.le, div_mul_eq_mul_div] at h
  exact (div_le_iff₀ (by positivity)).mp h

lemma liftBound {N : ℕ} {l u : Fin N → ℝ} {a b C : ℝ}
    (hl : ∀ k, 1 ≤ l k) (hc : 0 ≤ C) (m : Fin N → ℝ)
    (hm : ∀ k, l k ^ (b - a) * |m k| ≤ C) :
    scaleNorm l b (fun k => m k * u k) ≤ C * scaleNorm l a u := by
  unfold scaleNorm
  rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg C), Finset.mul_sum]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun k _ => ?_
  have hk := lt_of_lt_of_le zero_lt_one (hl k)
  have h := hm k
  rw [Real.rpow_sub hk, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h
  have sqr (s : ℝ) : l k ^ (2 * s) = (l k ^ s) ^ 2 := by
    rw [mul_comm, Real.rpow_mul hk.le, Real.rpow_two]
  rw [sqr, sqr, mul_pow, ← mul_assoc, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simpa only [mul_pow, sq_abs] using pow_le_pow_left₀ (by positivity) h 2

end OMA.Aux_mo_485609

open OMA.Aux_mo_485609

theorem OMA.solution : type_of% @OMA.S_mo_485609.main := by
  intro N l u t a b hl ht _ _
  have ht' := zero_lt_one.trans_le ht
  have pos (k) := zero_lt_one.trans_le (hl k)
  have xp (k) := div_pos (pos k) ht'
  refine ⟨?_, ?_, ?_⟩
  · have := constPos (b - a)
    apply liftBound hl (by positivity) (fun k => exp (-(l k / t)))
    intro k
    rw [abs_of_pos (exp_pos _)]
    rcases le_total (b - a) 0 with h | h
    · rw [max_eq_right h, smoothConst, if_pos h, Real.rpow_zero, one_mul]
      exact mul_le_one₀ ((Real.rpow_le_rpow_of_exponent_le (hl k) h).trans_eq
        (Real.rpow_zero _)) (exp_pos _).le (exp_le_one_iff.mpr (neg_nonpos.mpr (xp k).le))
    · rw [max_eq_left h]
      exact transfer (pos k) ht' (peak (xp k) h)
  · intro hba hab
    simp_rw [← sub_one_mul]
    apply liftBound hl (by positivity) (fun k => exp (-(l k / t)) - 1)
    intro k
    rw [abs_of_nonpos (sub_nonpos.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (xp k).le))),
      neg_sub, ← one_mul (t ^ (b - a))]
    apply transfer (pos k) ht'
    set x := l k / t
    have hx : 0 < x := xp k
    rcases le_total x 1 with h | h
    · calc
        _ ≤ x ^ (b - a) * x := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith [add_one_le_exp (-x)]
        _ = x ^ (b - a + 1) := by rw [Real.rpow_add hx, Real.rpow_one]
        _ ≤ 1 := (Real.rpow_le_rpow_of_exponent_ge hx h (by linarith : 0 ≤ b - a + 1)).trans_eq
          (Real.rpow_zero _)
    · apply mul_le_of_le_one_right (by positivity) (sub_le_self _ (exp_pos _).le) |>.trans
      exact (Real.rpow_le_rpow_of_exponent_le h (sub_nonpos.mpr hba)).trans_eq (Real.rpow_zero _)
  · intro h
    have := constPos (b - a + 1)
    apply liftBound hl (by positivity) (fun k => l k / t ^ 2 * exp (-(l k / t)))
    intro k
    have hk := pos k
    rw [abs_of_pos (by positivity), Real.rpow_sub ht', Real.rpow_one]
    have bound := transfer hk ht' (peak (xp k) h)
    rw [Real.rpow_add hk, Real.rpow_one, Real.rpow_add ht', Real.rpow_one] at bound
    refine le_trans (le_of_eq ?_) ((div_le_div_of_nonneg_right bound (sq_nonneg t)).trans_eq ?_)
    · ring
    · field_simp
