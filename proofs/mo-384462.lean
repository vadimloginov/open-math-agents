import OMAStatements.S_mo_384462
import Mathlib

-- Problem: mo-384462
-- Upstream: https://mathoverflow.net/questions/384462
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_384462
open ComplexConjugate

noncomputable def term (L s : ℝ) (n : ℕ) (a : ℂ) (t : ℝ) :=
  a * Complex.exp (-(n : ℂ) * ((s : ℂ) + (t : ℂ) * Complex.I) * (L : ℂ))

lemma off (L s : ℝ) (hL : 0 < L) (n m : ℕ) (h : m ≠ n) (a b : ℂ) :
    (∫ t in (0 : ℝ)..(2 * Real.pi / L), term L s n a t * conj (term L s m b t)) = 0 := by
  let c : ℂ := ((m : ℂ) - n) * Complex.I * L
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast h))
    Complex.I_ne_zero) (by exact_mod_cast hL.ne')
  have e : Complex.exp (c * ((2 * Real.pi / L : ℝ) : ℂ)) = 1 := by
    have hl : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    rw [show c * ((2 * Real.pi / L : ℝ) : ℂ) =
        m * (2 * Real.pi * Complex.I) - n * (2 * Real.pi * Complex.I) by
          unfold c
          push_cast
          field_simp]
    rw [Complex.exp_sub, Complex.exp_nat_mul, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I]
    simp
  have f (t : ℝ) : term L s n a t * conj (term L s m b t) =
      (a * conj b * Complex.exp (-((n : ℂ) + m) * s * L)) * Complex.exp (c * t) := by
    unfold term c
    simp only [map_mul, ← Complex.exp_conj, map_add, map_neg, map_natCast,
      Complex.conj_ofReal, Complex.conj_I]
    rw [mul_mul_mul_comm a, ← Complex.exp_add, mul_assoc (a * conj b), ← Complex.exp_add]
    ring_nf
  simp_rw [f]
  rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex hc, e]
  simp

lemma diag (q s T : ℝ) (hq : 0 < q) (n : ℕ) (a : ℂ) :
    (∫ t in (0 : ℝ)..T, term (Real.log q) s n a t * conj (term (Real.log q) s n a t)) =
      (T : ℂ) * ↑(‖a‖ ^ 2 * q ^ (-(2 * (n : ℝ)) * s)) := by
  have f (t : ℝ) : term (Real.log q) s n a t * conj (term (Real.log q) s n a t) =
      ((‖a‖ ^ 2 * q ^ (-(2 * (n : ℝ)) * s) : ℝ) : ℂ) := by
    unfold term
    rw [Real.rpow_def_of_pos hq]
    simp only [map_mul, ← Complex.exp_conj, map_add, map_neg, map_natCast,
      Complex.conj_ofReal, Complex.conj_I]
    rw [mul_mul_mul_comm a, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_exp]
    push_cast
    ring_nf
  simp_rw [f]
  rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul]

end OMA.Aux_mo_384462

open OMA.Aux_mo_384462 OMA.S_mo_384462 ComplexConjugate

theorem OMA.solution : type_of% @OMA.S_mo_384462.main := by
  intro q hq N a s T
  have hp : 0 < q := by linarith
  have hl := Real.log_pos hq
  refine ⟨?_, ?_, ?_⟩
  · have ht : 0 < T := by unfold T; positivity
    rw [← div_eq_inv_mul, div_eq_iff ht.ne', mul_comm _ T]
    apply Complex.ofReal_injective
    rw [← intervalIntegral.integral_ofReal, Complex.ofReal_mul, Complex.ofReal_sum,
      Finset.mul_sum]
    let F (i : Fin N) := term (Real.log q) s i.val (a i)
    have expand (t : ℝ) : ((‖dirichletPoly q N a s t‖ ^ 2 : ℝ) : ℂ) =
        ∑ i, ∑ j, F i t * conj (F j t) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      change (∑ i, F i t) * conj (∑ j, F j t) = _
      simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum]
    have cont (i : Fin N) : Continuous (F i) := by
      unfold F term
      fun_prop
    simp_rw [expand]
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i _
      rw [intervalIntegral.integral_finsetSum, Finset.sum_eq_single i]
      · exact diag q s T hp i.val (a i)
      · intro j _ hj
        exact off (Real.log q) s hl i.val j.val (fun h => hj (Fin.ext h)) (a i) (a j)
      · simp
      · intro j _
        exact ((cont i).mul (cont j).star).intervalIntegrable _ _
    · intro i _
      apply Continuous.intervalIntegrable
      apply continuous_finsetSum
      intro j _
      exact (cont i).mul (cont j).star
  · intro hs
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) (sub_nonneg.mpr hs)]
  · intro hs _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_left_comm, ← Real.rpow_add hp]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    have hi : (i.val : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_sub_one_of_lt i.isLt
    nlinarith [mul_le_mul_of_nonneg_right hi (show 0 ≤ 1 - 2 * s by linarith)]
