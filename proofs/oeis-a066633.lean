import OMAStatements.S_oeis_a066633
import Mathlib

-- Problem: oeis-a066633
-- Upstream: https://oeis.org/A066633
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_oeis_a066633

open OMA.S_oeis_a066633

theorem reduce (m k : ℕ) (hk : 1 ≤ k) (hm : k ≤ m) :
    T m k = T (m - k) k + Fintype.card (Nat.Partition (m - k)) := by
  classical
  unfold T
  calc
    (∑ p : Nat.Partition m, p.parts.count k) =
        ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition m => k ∈ p.parts),
          p.parts.count k := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p _ hp
      exact Multiset.count_eq_zero.mpr (by simpa using hp)
    _ = ∑ p : {p : Nat.Partition m // k ∈ p.parts}, p.val.parts.count k := by
      apply Finset.sum_subtype
      intro p
      simp
    _ = ∑ p : Nat.Partition (m - k), (p.parts.count k + 1) := by
      symm
      apply Fintype.sum_equiv (Nat.Partition.partitionWithPartEquiv hk hm).symm
      intro p
      simp
    _ = _ := by simp [Finset.sum_add_distrib]

end OMA.Aux_oeis_a066633

theorem OMA.solution : type_of% @OMA.S_oeis_a066633.main := by
  intro n k hk
  simpa using OMA.Aux_oeis_a066633.reduce (n + k) k hk (by omega)
