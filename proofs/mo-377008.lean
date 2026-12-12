import OMAStatements.S_mo_377008
import Mathlib

-- Problem: mo-377008
-- Upstream: https://mathoverflow.net/questions/377008
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open MeasureTheory


namespace OMA.Aux_mo_377008

variable {N : ℕ}

lemma rearrange (P A : Matrix (Fin N) (Fin N) ℝ) (v w : Fin N → ℝ) :
    (∑ i, ∑ j, P i j * v i * (∑ k, A j k * w k)) =
    ∑ i, ∑ k, (P * A) i k * (v i * w k) := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intros
  ring

lemma symmForm (P A : Matrix (Fin N) (Fin N) ℝ) (hp : P.transpose = P)
    (v : Fin N → ℝ) :
    (∑ i, ∑ j, (P * A + A.transpose * P) i j * v i * v j) =
    2 * ∑ i, ∑ j, (P * A) i j * (v i * v j) := by
  have ht : A.transpose * P = (P * A).transpose := by rw [Matrix.transpose_mul, hp]
  rw [ht, two_mul]
  simp only [Matrix.add_apply, Matrix.transpose_apply, add_mul, Finset.sum_add_distrib,
    mul_assoc]
  congr 1
  rw [Finset.sum_comm]
  simp only [mul_comm (v _) (v _)]

lemma integrate (M : Matrix (Fin N) (Fin N) ℝ) (a b : ℝ)
    (v w : Fin N → ℝ → ℝ) (hv : ∀ i, Continuous (v i)) (hw : ∀ i, Continuous (w i)) :
    (∫ x in a..b, ∑ i, ∑ j, M i j * (v i x * w j x)) =
    ∑ i, ∑ j, M i j * (∫ x in a..b, v i x * w j x) := by
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_finsetSum]
    · simp only [intervalIntegral.integral_const_mul]
    · intro j _
      exact (continuous_const.mul ((hv i).mul (hw j))).intervalIntegrable _ _
  · intro i _
    apply Continuous.intervalIntegrable
    exact continuous_finsetSum _ fun j _ => continuous_const.mul ((hv i).mul (hw j))

end OMA.Aux_mo_377008

open OMA.Aux_mo_377008

theorem OMA.solution : type_of% @OMA.S_mo_377008.main := by
  constructor
  · dsimp
    constructor
    · norm_num [Fin.sum_univ_two]
    · intro v
      norm_num [Fin.sum_univ_two, Matrix.mul_apply]
      linarith [sq_nonneg (9 * v 0 + 20 * v 1), sq_nonneg (v 1)]
  intro N A P c a b u _ hab hp hq hu hd hdd ha hb
  have hc := fun i => (hd i).continuous
  suffices he :
      2 * (∫ x in a..b, ∑ i, ∑ j, P i j * u i x * (∑ k, A j k * deriv (deriv (u k)) x)) =
      -(∫ x in a..b, ∑ i, ∑ j, (P * A + A.transpose * P) i j * deriv (u i) x * deriv (u j) x) by
    refine ⟨he, ?_⟩
    rw [he, neg_mul, neg_le_neg_iff, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hab
    · apply Continuous.intervalIntegrable
      exact continuous_const.mul (continuous_finsetSum _ fun i _ => (hc i).pow 2)
    · apply Continuous.intervalIntegrable
      exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        (continuous_const.mul (hc i)).mul (hc j)
    · intro x _
      exact hq (fun i => deriv (u i) x)
  simp_rw [rearrange P A (fun i => u i _) (fun k => deriv (deriv (u k)) _),
    symmForm P A hp (fun i => deriv (u i) _)]
  rw [intervalIntegral.integral_const_mul, integrate _ a b u (fun k => deriv (deriv (u k)))
    (fun i => (hu i).continuous) hdd, integrate _ a b _ _ hc hc]
  have hi (i j : Fin N) :
      (∫ x in a..b, u i x * deriv (deriv (u j)) x) =
      -(∫ x in a..b, deriv (u i) x * deriv (u j) x) := by
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x _ => (hu i x).hasDerivAt) (fun x _ => (hd j x).hasDerivAt)
      ((hc i).intervalIntegrable a b) ((hdd j).intervalIntegrable a b)]
    simp [ha, hb]
  simp only [hi, mul_neg, Finset.sum_neg_distrib]
