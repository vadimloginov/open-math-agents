import OMAStatements.S_mo_476159
import Mathlib

-- Problem: mo-476159
-- Upstream: https://mathoverflow.net/questions/476159
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_476159.main := by
  intro a b ha hb
  unfold OMA.S_mo_476159.switchDiff
  refine ⟨⟨lt_min ha hb, ?_⟩, ?_, ?_⟩
  · intro x hx
    rw [if_pos hx]
    split
    · exact ⟨min_le_left _ _, le_max_left _ _⟩
    · exact ⟨min_le_right _ _, le_max_right _ _⟩
  · intro x hx
    rw [if_neg (not_lt.mpr (hx.trans zero_le_one)), if_neg (not_lt.mpr hx)]
  · intro n x hx hm
    have pos (i : Fin (n + 1)) : 0 < x i :=
      hx.trans_le (hm.monotone (Fin.zero_le i))
    let f (i : Fin (n + 1)) : ℝ := if 1 < x i then |a - b| else 0
    have step (k : Fin n) :
        |(if 1 < x k.succ then a else b) - (if 1 < x k.castSucc then a else b)| =
          f k.succ - f k.castSucc := by
      by_cases h : 1 < x k.castSucc
      · have h' : 1 < x k.succ := h.trans (hm Fin.castSucc_lt_succ)
        simp [f, h, h']
      · by_cases h' : 1 < x k.succ <;> simp [f, h, h']
    have tel : (∑ k : Fin n, (f k.succ - f k.castSucc)) = f (Fin.last n) - f 0 := by
      have e := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
      rw [Finset.sum_sub_distrib]
      exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm _ (f 0), e, add_comm])
    simp only [if_pos (pos _), step, tel]
    constructor
    · have h0 : 0 ≤ f 0 := by unfold f; split; exacts [abs_nonneg _, le_rfl]
      apply (sub_le_self _ h0).trans
      unfold f
      split; exacts [le_rfl, abs_nonneg _]
    · intro h h'
      simp [f, h', not_lt.mpr h]
