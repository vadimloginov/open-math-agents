import OMAStatements.S_mo_294333
import Mathlib

-- Problem: mo-294333
-- Upstream: https://mathoverflow.net/questions/294333
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open MeasureTheory


open OMA.S_mo_294333

theorem OMA.solution : type_of% @OMA.S_mo_294333.main := by
  constructor
  · intro n Λ a u v x hs hu hv hfu hfv
    have cross : (∑ i, partialDeriv i v x * flux Λ u x i) =
        ∑ i, partialDeriv i u x * flux Λ v x i := by
      simp only [flux, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [show Λ x j i = Λ x i j from congrArg (fun M => M i j) hs]
      ring
    unfold ellipticOp divOp
    simp only [mul_sub, Finset.mul_sum]
    calc
      _ = ∑ i, ((partialDeriv i v x * flux Λ u x i +
            v x * partialDeriv i (fun y => flux Λ u y i) x) -
          (partialDeriv i u x * flux Λ v x i +
            u x * partialDeriv i (fun y => flux Λ v y i) x)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, cross]
          ring
      _ = _ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have h := (((hv i).hasDerivAt.mul (hfu i).hasDerivAt).sub
            ((hu i).hasDerivAt.mul (hfv i).hasDerivAt)).deriv
          simp only [Function.update_eq_self] at h
          exact h.symm
  · intro a b u v lam q hu hv hfu hfv hint
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => v x * (lam x * deriv u x) - u x * (lam x * deriv v x)) ?_ hint
    intro x hx
    convert (((hv x hx).hasDerivAt.mul (hfu x hx).hasDerivAt).sub
      ((hu x hx).hasDerivAt.mul (hfv x hx).hasDerivAt)) using 1
    · rfl
    ring
