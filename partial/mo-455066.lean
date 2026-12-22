import OMAStatements.S_mo_455066
import Mathlib

-- ID: mo-455066
-- UTC: 2026-12-22T14:22:01Z
-- Source: 04779deef12c8ee71140bd3db052d32b383a8ab5
-- Model: GPT-6
-- It remains to construct a strictly positive invariant operator for arbitrary
-- uniformly bounded groups of compact perturbations of the identity.

open OMA.S_mo_455066
open scoped InnerProductSpace ComplexOrder CStarAlgebra

theorem OMA.partial_1 (G : Subgroup InvertibleOperator) (A : Operator)
    (ha : IsStrictlyPositive A)
    (hinv : ∀ T : G, star (T.val : Operator) * A * (T.val : Operator) = A) :
    ∃ S : InvertibleOperator, ∀ (T : G) (x : H),
      ‖S (T.val (S.symm x))‖ = ‖x‖ := by
  have factor (D : Type) [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
      (a : D) (h : IsStrictlyPositive a) : ∃ b : D, IsUnit b ∧ star b * b = a := by
    refine ⟨CFC.sqrt a, (IsStrictlyPositive.sqrt a h).isUnit, ?_⟩
    rw [(CFC.sqrt_nonneg a).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self a h.nonneg]
  obtain ⟨B, hu, e⟩ := factor Operator A ha
  let S := ContinuousLinearEquiv.ofUnit hu.unit
  have form (y : H) : ‖S y‖ ^ 2 = RCLike.re ⟪y, A y⟫_ℂ := by
    have hS : S y = B y := rfl
    rw [hS, ← e, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq]
  refine ⟨S, fun T x => ?_⟩
  have eq (y : H) : ‖S (T.val y)‖ ^ 2 = ‖S y‖ ^ 2 := by
    rw [form, form y]
    conv => rhs; rw [← hinv T]
    rw [mul_apply_eq_comp, mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    rfl
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simpa using eq (S.symm x))

theorem OMA.partial_2 (G : Subgroup InvertibleOperator) [Finite G] :
    ∃ S : InvertibleOperator, ∀ (T : G) (x : H),
      ‖S (T.val (S.symm x))‖ = ‖x‖ := by
  let := Fintype.ofFinite G
  let F : G → Operator := fun T => T.val
  let q : G → Operator := fun T => star (F T) * F T
  apply OMA.partial_1 G (∑ T, q T)
  · apply IsStrictlyPositive.of_le isStrictlyPositive_one
    have e : F 1 = 1 := rfl
    simpa only [q, e, star_one, one_mul] using
      (Finset.single_le_sum (f := q) (fun T _ => star_mul_self_nonneg (F T))
        (Finset.mem_univ (1 : G)))
  · intro T
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulRight T) q)
    apply Finset.sum_congr rfl
    intro U _
    change star (F T) * (star (F U) * F U) * F T =
      star (F U * F T) * (F U * F T)
    simp only [star_mul, mul_assoc]
