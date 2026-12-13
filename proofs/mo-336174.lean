import OMAStatements.S_mo_336174
import Mathlib

-- Problem: mo-336174
-- Upstream: https://mathoverflow.net/questions/336174
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped Polynomial


open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_336174.main := by
  intro R inst
  let I := Ideal.span ({X 0 + X 1, X 0 * X 1} : Set (MvPolynomial (Fin 2) R))
  let J := Ideal.span ({Polynomial.X ^ 2} : Set R[X])
  let q := Ideal.Quotient.mkₐ R I
  let p := Ideal.Quotient.mkₐ R J
  let t := p Polynomial.X
  have ht : t ^ 2 = 0 := by
    unfold t
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hs : q (X 0) + q (X 1) = 0 := by
    rw [← map_add]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hn : -q (X 0) = q (X 1) := (eq_neg_of_add_eq_zero_right hs).symm
  have hm : q (X 0) * q (X 1) = 0 := by
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  let f : MvPolynomial (Fin 2) R →ₐ[R] R[X] ⧸ J :=
    aeval (fun i => if i = 0 then t else -t)
  have f0 : f (X 0) = t := by simp [f]
  have f1 : f (X 1) = -t := by simp [f]
  have hf : I ≤ RingHom.ker f := by
    apply Ideal.span_le.mpr
    intro a ha
    rcases ha with rfl | ha
    · change f _ = 0
      rw [map_add, f0, f1, add_neg_cancel]
    · obtain rfl := Set.mem_singleton_iff.mp ha
      change f _ = 0
      rw [map_mul, f0, f1, _root_.mul_neg t t, ← sq, ht, neg_zero]
  let g : R[X] →ₐ[R] MvPolynomial (Fin 2) R ⧸ I := Polynomial.aeval (q (X 0))
  have gx : g Polynomial.X = q (X 0) := Polynomial.aeval_X _
  have hg : J ≤ RingHom.ker g := by
    apply Ideal.span_le.mpr
    intro a ha
    obtain rfl := Set.mem_singleton_iff.mp ha
    change g _ = 0
    rw [map_pow, gx, sq]
    rw [← hn, _root_.mul_neg (q (X 0)) (q (X 0)), neg_eq_zero] at hm
    exact hm
  let F := Ideal.Quotient.liftₐ I f (fun _ h => hf h)
  let G := Ideal.Quotient.liftₐ J g (fun _ h => hg h)
  have Fq (a) : F (q a) = f a := rfl
  have Gt : G t = q (X 0) := gx
  refine ⟨AlgEquiv.ofAlgHom F G ?_ ?_⟩
  · apply Ideal.Quotient.algHom_ext R
    apply Polynomial.algHom_ext
    change F (G t) = t
    rw [Gt, Fq, f0]
  · apply Ideal.Quotient.algHom_ext R
    apply MvPolynomial.algHom_ext
    intro i
    change G (F (q (X i))) = q (X i)
    rw [Fq]
    fin_cases i
    · exact (congrArg G f0).trans Gt
    · change G (f (X 1)) = q (X 1)
      rw [f1, map_neg, Gt, hn]
