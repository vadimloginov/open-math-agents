import OMAStatements.S_mo_223702
import Mathlib

-- Problem: mo-223702
-- Upstream: https://mathoverflow.net/questions/223702
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_223702

lemma vanish {R : Type*} [CommRing R] (p s : ℕ → R)
    (recurrence : ∀ k : ℕ, 1 ≤ k →
      s k + (∑ j ∈ Finset.Ico 1 k, (-1 : R) ^ j * p j * s (k - j)) +
        (-1 : R) ^ k * (k : R) * p k = 0)
    (hp : ∀ k : ℕ, 1 ≤ k → p k = 0) (k : ℕ) (hk : 1 ≤ k) : s k = 0 := by
  have hs : (∑ j ∈ Finset.Ico 1 k, (-1 : R) ^ j * p j * s (k - j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [hp j (Finset.mem_Ico.mp hj).1]
  simpa only [hs, hp k hk, mul_zero, add_zero] using recurrence k hk

end OMA.Aux_mo_223702

theorem OMA.solution : type_of% @OMA.S_mo_223702.main := by
  constructor
  · intro R _ _ p s
    exact OMA.Aux_mo_223702.vanish p s
  · intro A _ R _ _ ph hinj hz a p hzero hrec hp
    have he : OMA.S_mo_223702.toRat a = OMA.S_mo_223702.toRat (0 : A) := by
      apply hinj
      rw [hz]
      funext k
      cases k with
      | zero => exact hzero
      | succ n => exact OMA.Aux_mo_223702.vanish p _ hrec hp _ (Nat.succ_pos n)
    obtain ⟨r, hr⟩ := Quotient.exact he
    refine ⟨r.val, r.property, ?_⟩
    change (r.val * 1) • a = (r.val * 1) • (0 : A) at hr
    simpa using hr
