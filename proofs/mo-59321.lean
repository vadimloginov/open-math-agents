import OMAStatements.S_mo_59321
import Mathlib

-- Problem: mo-59321
-- Upstream: https://mathoverflow.net/questions/59321
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped BigOperators


namespace OMA.Aux_mo_59321

open Finset YoungDiagram OMA.S_mo_59321

lemma row_sum (i n : ℕ) :
    (n : ℤ) * (n - 2 * (i : ℤ) - 1) = 2 * ∑ j ∈ range n, ((j : ℤ) - i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ← ih, Nat.cast_succ]
    ring

lemma contents (ν : YoungDiagram) :
    cutAndJoinEigenvalue ν = 2 * ∑ b ∈ ν.cells, ((b.2 : ℤ) - b.1) := by
  have h : ∀ b ∈ ν.cells, Prod.fst b ∈ range (ν.colLen 0) := by
    rintro ⟨i, j⟩ hb
    exact mem_range.mpr ((mem_iff_lt_colLen.mp hb).trans_le (ν.colLen_anti 0 j (Nat.zero_le j)))
  rw [← sum_fiberwise_of_maps_to h, Finset.mul_sum]
  unfold cutAndJoinEigenvalue
  refine sum_congr rfl fun i _ => ?_
  rw [show ν.cells.filter (fun b => b.1 = i) = ν.row i from rfl,
    row_eq_prod, sum_product, sum_singleton]
  exact row_sum i (ν.rowLen i)

end OMA.Aux_mo_59321

theorem OMA.solution : type_of% @OMA.S_mo_59321.main := by
  intro ν
  refine ⟨OMA.Aux_mo_59321.contents ν, ?_⟩
  rw [OMA.Aux_mo_59321.contents, OMA.Aux_mo_59321.contents, ← mul_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_equiv (Equiv.prodComm ℕ ℕ)
  · intro b
    exact YoungDiagram.mem_transpose
  · intro b _
    exact (neg_sub _ _).symm
