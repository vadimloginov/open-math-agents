import OMAStatements.S_mo_258710
import Mathlib

-- Problem: mo-258710
-- Upstream: https://mathoverflow.net/questions/258710
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_258710

theorem OMA.solution : type_of% @OMA.S_mo_258710.main := by
  classical
  refine ⟨fun _ _ h => Classical.axiomOfChoice h, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ _ h => ⟨fun n => (h n).val, fun n => (h n).property⟩,
      fun _ _ _ _ => rfl, fun _ h => Classical.axiomOfChoice h, ?_⟩
    have tail (n : ℕ) : CauchyTail reciprocal n n := by
      intro k m hk hm
      have bound (i : ℕ) (hi : n ≤ i) : 0 ≤ reciprocal i ∧ reciprocal i ≤ reciprocal n := by
        unfold reciprocal
        exact ⟨by positivity, one_div_le_one_div_of_le (by positivity) (by gcongr)⟩
      have a := bound k hk
      have b := bound m hm
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact ⟨fun n => ⟨n, tail n⟩, fun _ => rfl⟩
  · let Q (n : ℕ) := ∃ c : Nat.Partrec.Code, Encodable.encode c = n ∧ (c.eval 0).Dom
    refine ⟨fun n b => b = decide (Q n), fun _ => ⟨_, rfl⟩, ?_⟩
    intro f hf hc
    apply ComputablePred.halting_problem 0
    refine ⟨Classical.decPred _, ?_⟩
    have eq (c : Nat.Partrec.Code) : Q (Encodable.encode c) ↔ (c.eval 0).Dom := by
      constructor
      · rintro ⟨b, hb, h⟩
        exact Encodable.encode_injective hb ▸ h
      · exact fun h => ⟨c, rfl, h⟩
    convert hc.comp Computable.encode using 1
    funext c
    rw [hf]
    simp [eq]
  · intro X inst A x d p test _ _
    by_cases hd : 0 < d
    · refine ⟨fun _ => (p 0).val, fun _ => (p 0).property.1, ?_, fun _ _ _ => hd⟩
      intro n k m _ _
      rw [dist_self]
      unfold scale
      positivity
    have bound (n k : ℕ) (hk : n ≤ k) : dist x (p k).val < scale n := by
      have le : scale k ≤ scale n := by
        unfold scale
        exact one_div_le_one_div_of_le (by positivity) (by gcongr)
      linarith [(p k).property.2]
    refine ⟨fun n => (p n).val, fun n => (p n).property.1, ?_, ?_⟩
    · intro n k m hk hm
      have h : 0 < scale n := by unfold scale; positivity
      exact (dist_triangle_left _ _ x).trans (by linarith [bound n k hk, bound n m hm])
    · intro a ha h
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos h)
      obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp ha _ (half_pos h)
      change scale n < _ at hn
      have b := hm (max n m) (le_max_right _ _)
      linarith [bound n (max n m) (le_max_left _ _), dist_triangle x (p (max n m)).val a]
  · intro X inst A x d hc hl
    by_cases hd : 0 < d
    · obtain ⟨a, ha, _⟩ := hl.2 1 one_pos
      exact ⟨a, ha, fun _ => hd⟩
    have hx : x ∈ closure A := by
      apply Metric.mem_closure_iff.mpr
      intro ε he
      obtain ⟨a, ha, h⟩ := hl.2 ε he
      exact ⟨a, ha, by linarith⟩
    rw [hc.isClosed.closure_eq] at hx
    exact ⟨x, hx, by simp⟩
