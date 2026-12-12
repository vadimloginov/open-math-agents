import OMAStatements.S_mo_477841
import Mathlib

-- Problem: mo-477841
-- Upstream: https://mathoverflow.net/questions/477841
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_477841
open OMA.S_mo_477841 Filter Topology

lemma denom (n : ℕ) :
    pochhammer (1 / 2) n * (n.factorial : ℂ) * 4 ^ n = ((2*n).factorial : ℂ) := by
  induction n with
  | zero => simp [pochhammer]
  | succ n ih =>
    rw [show 2 * (n+1) = 2*n+1+1 by omega, Nat.factorial_succ (2*n+1),
      Nat.factorial_succ (2*n), Nat.factorial_succ n, pow_succ]
    unfold pochhammer at *
    rw [Finset.prod_range_succ]
    push_cast
    rw [← ih]
    ring

lemma term (w : ℂ) (n : ℕ) :
    (-w ^ 2 / 4) ^ n / (pochhammer (1 / 2) n * (n.factorial : ℂ)) =
    (-1)^n * w^(2*n) / ((2*n).factorial : ℂ) := by
  rw [← denom, div_pow, div_div, pow_mul]
  ring

noncomputable def p (a : ℂ) (n : ℕ) := ∏ j ∈ Finset.range n, (1 + (j : ℂ) * a⁻¹)

lemma bound (a : ℂ) (ha : ‖a⁻¹‖ ≤ 1) (n : ℕ) :
    ‖p a n‖ * (n.factorial : ℝ) ≤ ((2*n).factorial : ℝ) := by
  induction n with
  | zero => simp [p]
  | succ n ih =>
    have h : ‖1 + (n : ℂ) * a⁻¹‖ ≤ 1 + (n : ℝ) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_mul, Complex.norm_natCast]
      gcongr
      exact mul_le_of_le_one_right (by positivity) ha
    rw [show 2 * (n+1) = 2*n+1+1 by omega, Nat.factorial_succ (2*n+1),
      Nat.factorial_succ (2*n), Nat.factorial_succ n]
    unfold p
    rw [Finset.prod_range_succ, norm_mul]
    push_cast
    calc
      _ = (‖p a n‖ * (n.factorial : ℝ)) * (‖1 + (n : ℂ) * a⁻¹‖ * (n+1 : ℝ)) := by
        unfold p
        ring
      _ ≤ ((2*n).factorial : ℝ) * ((2*n+1+1 : ℝ) * (2*n+1)) := by
        gcongr <;> linarith
      _ = _ := by ring

end OMA.Aux_mo_477841

open OMA.S_mo_477841 OMA.Aux_mo_477841 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_477841.main := by
  intro w
  constructor
  · unfold hyp0F1
    simp_rw [term]
    exact (Complex.hasSum_cos w).tsum_eq
  have hi : Tendsto (fun a : ℂ => a⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_inv]
    exact tendsto_inv_atTop_zero.comp tendsto_norm_cocompact_atTop
  have hp (n : ℕ) : Tendsto (fun a => p a n) (cocompact ℂ) (𝓝 1) := by
    unfold p
    have h := tendsto_finsetProd (f := fun (j : ℕ) (a : ℂ) => 1 + (j : ℂ) * a⁻¹)
      (a := fun _ => (1 : ℂ)) (x := cocompact ℂ) (Finset.range n)
      (fun j _ => by simpa using (hi.const_mul (j : ℂ)).const_add 1)
    simpa using h
  let c := fun n : ℕ => (-1 : ℂ)^n * w^(2*n) / ((2*n).factorial : ℂ)
  have ht : Tendsto (fun a => ∑' n, p a n * c n) (cocompact ℂ) (𝓝 (Complex.cos w)) := by
    rw [← (Complex.hasSum_cos w).tsum_eq]
    refine tendsto_tsum_of_dominated_convergence (Real.summable_pow_div_factorial (‖w‖ ^ 2))
      (fun n => ?_) ?_
    · simpa [c] using (hp n).mul_const (c n)
    filter_upwards [hi.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with a ha n
    have hb := bound a (by simpa [Metric.mem_ball] using ha.le) n
    simp only [c, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast, pow_mul]
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ = (‖w‖ ^ 2) ^ n * (‖p a n‖ * (n.factorial : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
  apply ht.congr'
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with a ha
  have hne : a ≠ 0 := norm_pos_iff.mp ha
  unfold hyp1F1
  apply tsum_congr
  intro n
  have he : p a n = pochhammer a n / a^n := by
    unfold p pochhammer
    simp_rw [show ∀ j : ℕ, 1 + (j : ℂ) * a⁻¹ = (a+j)/a from fun j => by field_simp]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
  unfold c
  rw [he, ← term, ← div_div (-w^2) 4 a, div_pow (-w^2 / 4) a]
  ring
