import OMAStatements.S_mo_412576
import Mathlib

-- Problem: mo-412576
-- Upstream: https://mathoverflow.net/questions/412576
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_412576

theorem OMA.solution : type_of% @OMA.S_mo_412576.main := by
  intro n
  let A : Matrix (Fin n → Bool) (Finset (Fin n)) ℝ :=
    Matrix.of fun x S => walshChar S x
  let B : Matrix (Finset (Fin n)) (Fin n → Bool) ℝ :=
    Matrix.of fun S x => ((2 : ℝ) ^ n)⁻¹ * walshChar S x
  have h : A * B = 1 := by
    ext x y
    simp only [Matrix.mul_apply, A, B, Matrix.of_apply, Matrix.one_apply,
      mul_left_comm (walshChar _ x) ((2 : ℝ) ^ n)⁻¹, ← Finset.mul_sum]
    simp only [walshChar, ← Finset.prod_mul_distrib]
    rw [← Finset.powerset_univ, ← Finset.prod_one_add]
    split
    · subst y
      have e (i : Fin n) :
          1 + (if x i then (-1 : ℝ) else 1) * (if x i then (-1 : ℝ) else 1) = 2 := by
        cases x i <;> norm_num
      simp only [e]
      simp
    · rename_i hne
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
      rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
      cases hx : x i <;> cases hy : y i <;> simp_all only [Bool.false_eq_true,
        ↓reduceIte, one_mul, mul_one, add_neg_cancel, ne_eq, not_true_eq_false]
  have inv (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
      f x = ∑ S : Finset (Fin n), OMA.S_mo_412576.fourierCoeff f S * walshChar S x := by
    have e : B.mulVec f = OMA.S_mo_412576.fourierCoeff f := by
      funext S
      simp only [Matrix.mulVec, dotProduct, B, Matrix.of_apply, OMA.S_mo_412576.fourierCoeff, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intros
      ring
    have t := congrFun (Matrix.mulVec_mulVec f A B) x
    rw [h, Matrix.one_mulVec, e] at t
    simpa only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, mul_comm] using t.symm
  refine ⟨?_, inv, ?_⟩
  · intro S T
    have h' : B * A = 1 :=
      (Matrix.mul_eq_one_comm_of_card_eq (Fin n → Bool) (Finset (Fin n)) ℝ (by simp)).mp h
    simpa only [Matrix.mul_apply, A, B, Matrix.of_apply, Matrix.one_apply,
      mul_assoc, ← Finset.mul_sum] using congrArg (fun M => M S T) h'
  · intro f
    calc
      _ = ∑ S : Finset (Fin n), ∑ x : Fin n → Bool,
          ((2 : ℝ) ^ n)⁻¹ * f x * (OMA.S_mo_412576.fourierCoeff f S * walshChar S x) := by
        apply Finset.sum_congr rfl
        intro S _
        rw [sq]
        conv_lhs => lhs; unfold OMA.S_mo_412576.fourierCoeff
        rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intros
        ring
      _ = _ := by
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        rw [← Finset.mul_sum, ← inv, sq, mul_assoc]
