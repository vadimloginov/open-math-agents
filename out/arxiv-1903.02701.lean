import OMAStatements.S_arxiv_1903_02701
import Mathlib
-- ID: arxiv-1903.02701
-- UTC: 2026-12-22T20:39:03Z
-- SHA: a1637af345545e6533c058554144216532ef82d6
-- Model: GPT-6

open OMA.S_arxiv_1903_02701
open scoped ComplexConjugate

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_02701.main := by
  intro n R
  have eq (X Y : Fin n → ℂ) :
      cqb R (Matrix.vecMulVec X Y) = bisectionalDefect R X Y := by
    unfold cqb bisectionalDefect
    rw [Complex.sub_re]
    congr 1
    · have h (r : ℝ) (z : ℂ) : r * z.re = ((r : ℂ) * z).re := by simp [Complex.mul_re]
      rw [h, Complex.ofReal_sum, Finset.sum_mul]
      congr 1
      simp only [Finset.mul_sum, Matrix.vecMulVec_apply, map_mul,
        Complex.normSq_eq_conj_mul_self]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    · simp only [Matrix.vecMulVec_apply, map_mul, mul_assoc, mul_comm, mul_left_comm]
  constructor
  · constructor
    · intro h X Y
      rw [← eq]
      exact h _ ⟨X,Y,rfl⟩
    · rintro h _ ⟨X,Y,rfl⟩
      rw [eq]
      exact h X Y
  · intro h X Y hx hy
    rw [← eq]
    apply h _ ⟨X,Y,rfl⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hy
    intro hz
    exact mul_ne_zero hi hj (congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A i j) hz)
