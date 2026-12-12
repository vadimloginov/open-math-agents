import OMAStatements.S_mo_229423
import Mathlib

-- Problem: mo-229423
-- Upstream: https://mathoverflow.net/questions/229423
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_229423 in
theorem OMA.solution : type_of% @OMA.S_mo_229423.main := by
  intro G _ _ _
  have hc : Continuous (OMA.S_mo_229423.commutator G) :=
    ((continuous_fst.mul continuous_snd).mul continuous_fst.inv).mul continuous_snd.inv
  refine ⟨hc, ?_, ?_, ?_⟩
  · intro x y
    simp [OMA.S_mo_229423.commutator, mul_assoc]
  · intro x y
    exact commutatorElement_eq_one_iff_commute
  · have hw (p : G × G) (hp : p.1 = 1 ∨ p.2 = 1) :
        OMA.S_mo_229423.commutator G p = 1 := by
      rcases hp with h | h <;> simp [OMA.S_mo_229423.commutator, h]
    have hr : ∀ p q, (wedgeSetoid G).r p q →
        OMA.S_mo_229423.commutator G p = OMA.S_mo_229423.commutator G q := by
      intro p q h
      rcases h with rfl | ⟨hp, hq⟩
      · rfl
      · exact (hw p hp).trans (hw q hq).symm
    refine ⟨Quotient.lift (OMA.S_mo_229423.commutator G) hr,
      ⟨continuous_quot_lift hr hc, fun _ => rfl⟩, ?_⟩
    intro f hf
    funext z
    exact Quotient.inductionOn z fun p => hf.2 p
