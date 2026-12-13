import OMAStatements.S_mo_418430
import Mathlib

-- Problem: mo-418430
-- Upstream: https://mathoverflow.net/questions/418430
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_418430
open ComplexConjugate
open OMA.S_mo_418430

lemma cross (a b : ℂ) (n m : ℕ) (h : m ≠ n) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
      a * Complex.exp (Complex.I * x) ^ n *
        conj (b * Complex.exp (Complex.I * x) ^ m)) = 0 := by
  let k := ((n : ℂ) - m) * Complex.I
  have hk : k ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast Ne.symm h)) Complex.I_ne_zero
  have e (x : ℝ) :
      a * Complex.exp (Complex.I * x) ^ n *
        conj (b * Complex.exp (Complex.I * x) ^ m) =
      a * conj b * Complex.exp (k * x) := by
    rw [map_mul, map_pow, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      mul_mul_mul_comm a _ (conj b), ← Complex.exp_add]
    unfold k
    congr 2
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex hk]
  have ek : Complex.exp (k * ↑(2 * Real.pi : ℝ)) = 1 := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat,
      show k * (2 * Real.pi) = n * (2 * Real.pi * Complex.I) -
        m * (2 * Real.pi * Complex.I) by unfold k; ring,
      Complex.exp_sub, Complex.exp_nat_mul, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I]
    simp
  rw [ek]
  simp

lemma parseval (N : ℕ) (c : ℕ → ℂ) (r : ℝ) :
    (1 / (2 * Real.pi)) *
      (∫ x in (0 : ℝ)..(2 * Real.pi),
        ‖polyEval N c ((r : ℂ) * Complex.exp (Complex.I * x))‖ ^ 2) =
      ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 * r ^ (2 * n) := by
  let a := fun n : ℕ => c n * (r : ℂ) ^ n
  let f := fun (n : ℕ) (x : ℝ) => a n * Complex.exp (Complex.I * x) ^ n
  have cf (n : ℕ) : Continuous (f n) := by unfold f; fun_prop
  have diag (n : ℕ) (x : ℝ) : f n x * conj (f n x) =
      ↑(‖c n‖ ^ 2 * r ^ (2 * n)) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    unfold f a
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp_I_mul_ofReal, one_pow, mul_one]
    rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, sq_abs, pow_mul r]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, ← intervalIntegral.integral_ofReal, Complex.ofReal_sum]
  have expand (x : ℝ) :
      (↑(‖polyEval N c ((r : ℂ) * Complex.exp (Complex.I * x))‖ ^ 2) : ℂ) =
      ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N, f n x * conj (f m x) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp only [polyEval, mul_pow, ← mul_assoc, map_sum, Finset.sum_mul, Finset.mul_sum, f, a]
    exact Finset.sum_comm
  simp_rw [expand]
  rw [intervalIntegral.integral_finsetSum, Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro n hn
    rw [intervalIntegral.integral_finsetSum, Finset.sum_eq_single_of_mem n hn]
    · simp_rw [diag]
      rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul,
        ← mul_assoc, ← Complex.ofReal_mul, one_div, inv_mul_cancel₀ (by positivity),
        Complex.ofReal_one, one_mul]
    · intro m _ hm
      exact cross (a n) (a m) n m hm
    · intro m _
      exact ((cf n).mul (cf m).star).intervalIntegrable _ _
  · intro n _
    apply Continuous.intervalIntegrable
    exact continuous_finsetSum _ fun m _ => (cf n).mul (cf m).star

end OMA.Aux_mo_418430

theorem OMA.solution : type_of% @OMA.S_mo_418430.main := by
  intro N c
  refine ⟨OMA.Aux_mo_418430.parseval N c, ?_, ?_⟩
  · intro r s hr hrs
    rw [OMA.Aux_mo_418430.parseval, OMA.Aux_mo_418430.parseval]
    exact Finset.sum_le_sum fun n _ =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrs _) (sq_nonneg _)
  · intro r hr hr1
    rw [OMA.Aux_mo_418430.parseval]
    exact Finset.sum_le_sum fun n _ =>
      mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hr hr1)
