import OMAStatements.S_mo_130132
import Mathlib

-- Problem: mo-130132
-- Upstream: https://mathoverflow.net/questions/130132
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_130132

namespace OMA.Aux_mo_130132

lemma shifts {n : ℕ} {ι : Type} [Fintype ι]
    {P : RootPairing ι ℤ (Lattice n) (Lattice n)} (b : P.Base) :
    inversionShift b = rhoShift b := by
  classical
  let _ := P.indexNeg
  funext w
  let e := P.weylGroupToPerm w
  let F := fun i => if b.IsPos (e.symm i) then P.root i else 0
  have hn (i : ι) : P.root (-i) = -P.root i :=
    P.root_eq_neg_iff.mpr rfl
  have he (i : ι) : e.symm (-i) = -e.symm i := by
    apply e.injective
    rw [e.apply_symm_apply]
    apply P.root.injective
    rw [hn, ← P.weylGroup_apply_root w, hn, smul_neg, P.weylGroup_apply_root]
    simp [e]
  have hw : w • twoRho b = ∑ i, F i := by
    rw [← e.sum_comp F]
    rw [twoRho, Finset.smul_sum, positive, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    simp only [F, Equiv.symm_apply_apply, P.weylGroup_apply_root, e]
  have hsplit : ∑ i, F i = ∑ i ∈ positive b, (F i + F (-i)) := by
    rw [Finset.sum_add_distrib, positive, Finset.sum_filter, Finset.sum_filter]
    rw [← Equiv.sum_comp (Equiv.neg ι) (fun i => if b.IsPos i then F (-i) else 0)]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : b.IsPos i <;> simp only [Equiv.neg_apply, neg_neg, RootPairing.Base.IsPos.neg_iff_not b, hi] <;> simp
  have h : w • twoRho b - twoRho b = inversionShift b w + inversionShift b w := by
    rw [hw, hsplit, twoRho, inversionShift, Finset.sum_filter, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : b.IsPos (e.symm i) <;>
      simp only [F, he, hn, RootPairing.Base.IsPos.neg_iff_not b, hi, ← show e = P.weylGroupToPerm w from rfl,
        sub_eq_add_neg] <;> simp
  funext j
  have hj := congrFun h j
  simp only [Pi.sub_apply, Pi.add_apply] at hj
  unfold rhoShift
  omega

end OMA.Aux_mo_130132

theorem OMA.solution : type_of% @OMA.S_mo_130132.main := by
  classical
  intro n ι _ P _ _ b p f _ _ μ _ whittaker character hCS hWeyl s
  have hd : denominator b ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply sub_ne_zero.mpr
    rw [AddMonoidAlgebra.one_def]
    change AddMonoidAlgebra.single (0 : Lattice n) (1 : ℂ) ≠ AddMonoidAlgebra.single (-P.root i) 1
    rw [Ne, AddMonoidAlgebra.single_left_inj one_ne_zero]
    exact Ne.symm (neg_ne_zero.mpr (P.ne_zero i))
  rw [OMA.Aux_mo_130132.shifts, ← hWeyl, ← mul_assoc] at hCS
  rw [mul_right_cancel₀ hd hCS]
  simp [deformedFactor, specialize, monomial]
