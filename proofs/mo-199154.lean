import OMAStatements.S_mo_199154
import Mathlib

-- Problem: mo-199154
-- Upstream: https://mathoverflow.net/questions/199154
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Sol199154
open OMA.S_mo_199154

lemma sumc {K X : Type} [Field K] [Fintype X] [DecidableEq X] (g : Equiv.Perm X) (c : K) :
    (∑ x, if g x = x then c else 0) = ((Finset.univ.filter fun x => g x = x).card : K) * c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

lemma sec {K X : Type} [Field K] [Fintype X] [DecidableEq X] (g : Equiv.Perm X) (n : ℕ) :
    second g n K = ((Finset.univ.filter fun x => g x = x).card : K) * n := by
  rw [← sumc]
  unfold second
  simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, Fintype.sum_prod_type, Prod.mk.injEq,
    and_true]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : g x = x
  · simp [h]
  · simp [h, Ne.symm h]

lemma fst {K X : Type} [Field K] [Fintype X] [DecidableEq X] {n : ℕ} (g : Equiv.Perm X)
    (W : Matrix (Fin n) (Fin n) K) :
    first g W = ((Finset.univ.filter fun x => g x = x).card : K) * W.trace := sumc g _

end OMA.Sol199154

open OMA.Sol199154 in
theorem OMA.solution : type_of% @OMA.S_mo_199154.main := by
  refine ⟨fun K X _ _ _ _ g n W => ⟨?_, ?_⟩, fun K _ _ => ?_⟩
  · rw [fst, sec, ← sub_eq_zero, ← mul_sub, mul_eq_zero, sub_eq_zero, Nat.cast_eq_zero,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    simp
  · rw [fst, sec, Matrix.trace_one, Fintype.card_fin]
  · refine ⟨⟨!![-1], !![-1], by ext i j; fin_cases i; fin_cases j; simp,
      by ext i j; fin_cases i; fin_cases j; simp⟩, ?_, ?_, ?_⟩
    · simp [OMA.S_mo_199154.first, Matrix.trace]
    · rw [sec]; simp
    · rw [fst, sec]; simp [Matrix.trace]; norm_num
