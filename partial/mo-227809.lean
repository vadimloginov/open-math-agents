import OMAStatements.S_mo_227809
import Mathlib

-- ID: mo-227809
-- UTC: 2026-12-22T23:12:37Z
-- SHA: 90c5147cc3c108b2c962e8a4f1a1cd7430ea7f1b
-- Model: GPT-6
-- It remains to prove cancellation over primes with logarithmic weights.
open Filter Finset ArithmeticFunction

theorem OMA.partial_1 (α : ℝ)
    (h : Tendsto (fun N : ℕ =>
      (∑ n ∈ Icc 1 N with n.Prime, (Real.log n : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (n : ℂ))) /
        (N : ℂ)) atTop (nhds 0)) :
    Tendsto (fun N : ℕ =>
      (∑ n ∈ Icc 1 N, (vonMangoldt n : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (n : ℂ))) /
        (N : ℂ)) atTop (nhds 0) := by
  let f (n : ℕ) := (vonMangoldt n : ℂ) *
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (n : ℂ))
  have hp : Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N with n.Prime, f n) / (N : ℂ))
      atTop (nhds 0) := by
    refine h.congr' (Eventually.of_forall fun N => ?_)
    apply congrArg (· / (N : ℂ))
    exact sum_congr rfl fun n hn => by
      simp only [f, vonMangoldt_apply_prime (mem_filter.mp hn).2]
  have he : Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N with ¬ n.Prime, f n) / (N : ℂ))
      atTop (nhds 0) := by
    obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds (x := C) |>.div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hn : 0 < (N : ℝ) := by exact_mod_cast hN
    rw [norm_div, Complex.norm_natCast]
    have hb := hC N
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast,
      show Ioc 0 N = Icc 1 N by ext; simp [Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]] at hb
    refine (div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) hn.le).trans
      (show C * Real.sqrt N / N ≤ C / Real.sqrt N from le_of_eq ?_)
    · refine le_trans (sum_le_sum fun n _ => ?_) hb
      simp [f, Complex.norm_exp, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
    · field_simp
      simp [Real.sq_sqrt hn.le]
  have ht := hp.add he
  simp only [add_zero] at ht
  refine ht.congr' (Eventually.of_forall fun N => ?_)
  dsimp only
  rw [← add_div, sum_filter_add_sum_filter_not]
