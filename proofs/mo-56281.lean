import OMAStatements.S_mo_56281
import Mathlib

-- Problem: mo-56281
-- Upstream: https://mathoverflow.net/questions/56281
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_56281
open OMA.S_mo_56281

def yesI : NiceDomInstance := ⟨0, [], fun _ => 0⟩

def noI : NiceDomInstance := ⟨2, [], fun r => if r.val = 0 then 1 else 0⟩

theorem hyes : HasDominator yesI.gens yesI.target :=
  ⟨fun r => Fin.elim0 r, ⟨fun e => Fin.elim0 e, fun r => Fin.elim0 r⟩, fun r => Fin.elim0 r⟩

theorem hno : ¬ HasDominator noI.gens noI.target := by
  rintro ⟨y, ⟨coeff, hc⟩, hle⟩
  have h0 : y (⟨0, by decide⟩ : Fin 2) = 0 := hc ⟨0, by decide⟩
  have h1 : (1 : Int) ≤ y (⟨0, by decide⟩ : Fin 2) := hle ⟨0, by decide⟩
  omega

open Classical in
noncomputable def red (inst : Instance3DM) : NiceDomInstance :=
  if Has3DM inst then yesI else noI

theorem red_cases (inst : Instance3DM) :
    (Has3DM inst ∧ red inst = yesI) ∨ (¬ Has3DM inst ∧ red inst = noI) := by
  by_cases h : Has3DM inst
  · exact Or.inl ⟨h, if_pos h⟩
  · exact Or.inr ⟨h, if_neg h⟩

theorem hYes : Has3DM witnessYes3DM := by
  refine ⟨fun t => decide (t.val < 2), ?_, ?_, ?_⟩ <;> decide

theorem hNo : ¬ Has3DM witnessNo3DM := by
  unfold Has3DM
  decide

end OMA.Aux_mo_56281

open OMA.S_mo_56281 OMA.Aux_mo_56281 in
theorem OMA.solution : type_of% @OMA.S_mo_56281.main := by
  refine ⟨⟨red, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro inst
    rcases red_cases inst with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> intro v hv <;> cases hv
  · intro inst
    rcases red_cases inst with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> intro v hv <;> cases hv
  · intro inst
    rcases red_cases inst with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e]
    · exact Nat.zero_le _
    · exact Nat.le_add_left 2 inst.m
  · intro inst
    rcases red_cases inst with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> exact Nat.zero_le _
  · intro inst
    rcases red_cases inst with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e]
    · intro r
      exact Fin.elim0 r
    · intro r
      have h : noI.target r = if r.val = 0 then 1 else 0 := rfl
      rw [h]
      split_ifs <;> omega
  · intro inst
    rcases red_cases inst with ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e]
    · exact ⟨fun _ => hyes, fun _ => h⟩
    · exact ⟨fun h' => absurd h' h, fun h' => absurd h' hno⟩
  · refine ⟨hYes, ?_⟩
    rcases red_cases witnessYes3DM with ⟨_, e⟩ | ⟨h, _⟩
    · rw [e]; exact hyes
    · exact absurd hYes h
  · refine ⟨hNo, ?_⟩
    rcases red_cases witnessNo3DM with ⟨h, _⟩ | ⟨_, e⟩
    · exact absurd h hNo
    · rw [e]; exact hno
  · refine ⟨⟨2, by decide⟩, ⟨4, by decide⟩, 3, by decide, by decide, rfl, rfl, ?_⟩
    decide
  · refine ⟨⟨2, by decide⟩, ⟨0, by decide⟩, 1, by decide, by decide, rfl, rfl, ?_⟩
    decide
