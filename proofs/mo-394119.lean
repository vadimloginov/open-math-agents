import OMAStatements.S_mo_394119
import Mathlib

-- Problem: mo-394119
-- Upstream: https://mathoverflow.net/questions/394119
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_394119

open OMA.S_mo_394119

lemma bij (A : Type) [Zero A] : Function.Bijective (pull (A := A)) := by
  constructor
  · intro a b h
    simpa [pull] using congrArg (fun s : PSections A => s.left 0) h
  · intro s
    refine ⟨s.left 0, ?_⟩
    have hl : (pull (s.left 0)).left = s.left := by
      funext j
      rcases lt_trichotomy j 0 with h | h | h
      · simp [pull, h.ne, s.neg j h]
      · simp [pull, h]
      · simp [pull, h.ne', s.agree j, s.pos j h]
    have hr : (pull (s.left 0)).right = s.right := hl.trans (funext s.agree)
    cases s
    exact PSections.mk.injEq _ _ _ _ _ _ _ _ _ _ |>.mpr ⟨hl, hr⟩

end OMA.Aux_mo_394119

theorem OMA.solution : type_of% @OMA.S_mo_394119.main := by
  open OMA.S_mo_394119 OMA.Aux_mo_394119 WeierstrassCurve in
    
    have ht (A : Type) [Zero A] : Function.Bijective (twice (A := A)) :=
      (bij (PSections A)).comp (bij A)
    refine ⟨?_, by norm_num, fun A _ => bij A, fun A _ => ht A, ?_⟩
    · constructor
      norm_num [isUnit_iff_ne_zero, curve, Δ, b₂, b₄, b₆, b₈]
    · rintro ⟨u, v, h⟩
      have e := congrArg Prod.snd ((ht (ℚ × ℚ)).1 (h (-1)))
      norm_num [infinityChart, finiteChart, eta] at e
