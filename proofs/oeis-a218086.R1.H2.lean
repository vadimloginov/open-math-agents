import OMAReductions.R_oeis_a218086_R1
import Mathlib

-- Step oeis-a218086.R1.H2: hypothesis H2 of reduction oeis-a218086.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a218086


namespace OMA.AuxStep

lemma bounds {m : ℕ} (h : m.Prime) :
    0 < m.divisors.card ∧ m.divisors.card < 3 := by
  rw [h.divisors, Finset.card_pair h.ne_one.symm]
  decide

lemma witness {n k : ℕ} (hc : Nat.primeCounting n = k)
    (hn : (mersenne n).Prime) (hk : k = 1 ∨ (mersenne k).Prime) :
    OMA.S_oeis_a218086.IsTerm n := by
  unfold OMA.S_oeis_a218086.IsTerm
  rw [hc]
  refine ⟨(bounds hn).1, (bounds hn).2, ?_⟩
  rcases hk with rfl | h
  · norm_num
  · exact bounds h

end OMA.AuxStep

theorem OMA.solution : OMA.R_oeis_a218086_R1.H2 := by
  have p2 : (mersenne 2).Prime := by decide
  have p3 := lucas_lehmer_sufficiency 3 (by decide) (by norm_num)
  have p5 := lucas_lehmer_sufficiency 5 (by decide) (by norm_num)
  have p7 := lucas_lehmer_sufficiency 7 (by decide) (by norm_num)
  have p17 := lucas_lehmer_sufficiency 17 (by decide) (by norm_num)
  have p31 := lucas_lehmer_sufficiency 31 (by decide) (by norm_num)
  have p127 := lucas_lehmer_sufficiency 127 (by decide) (by norm_num)
  intro n hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · exact OMA.AuxStep.witness (k := 1) (by decide) p2 (.inl rfl)
  · exact OMA.AuxStep.witness (by decide) p3 (.inr p2)
  · exact OMA.AuxStep.witness (by decide) p5 (.inr p3)
  · exact OMA.AuxStep.witness (by decide) p17 (.inr p7)
  · exact OMA.AuxStep.witness (by decide +kernel) p127 (.inr p31)
