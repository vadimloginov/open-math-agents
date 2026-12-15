import OMAStatements.S_mo_274979
import Mathlib

-- Problem: mo-274979
-- Upstream: https://mathoverflow.net/questions/274979
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_274979

open OMA.S_mo_274979

def model : Rank2FlipData where
  D1 := (0, 1)
  C1 := (1, 0)
  C1plus := (-1, 0)
  C2 := (0, 1)
  C2plus := (0, 1)
  flipScale := 1
  flipScale_pos := by decide
  D1_contracts_C1 := by decide
  D1_pos_C2 := by decide
  D1_pos_C2plus := by decide
  flip_sign_reversal := by intro D; simp [pair]
  semiAmplePlus := fun D => D.1 ≤ 0 ∧ 0 ≤ D.2
  semiAmplePlus_implies_nefPlus := by simp [pair]
  amplePlus_implies_semiAmplePlus := by
    intro D h
    simp [pair] at h
    exact ⟨h.1.le, h.2.le⟩
  baseLocusInR := fun D => 0 < D.2
  ampleX_implies_baseLocusInR := by
    intro D h
    simpa [pair] using h.2

end OMA.Aux_mo_274979

theorem OMA.solution : type_of% @OMA.S_mo_274979.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F
    exact ⟨by rw [F.flip_sign_reversal, F.D1_contracts_C1, mul_zero], F.D1_pos_C2plus.le⟩
  · intro F D h₁ h₂
    refine ⟨F.ampleX_implies_baseLocusInR D ⟨h₁, h₂⟩, ?_⟩
    intro h
    have hn := (F.semiAmplePlus_implies_nefPlus D h).1
    rw [F.flip_sign_reversal] at hn
    exact (mul_neg_of_neg_of_pos (neg_neg_of_pos F.flipScale_pos) h₁).not_ge hn
  · intro F D h₁ h₂
    apply F.amplePlus_implies_semiAmplePlus
    rw [F.flip_sign_reversal]
    exact ⟨mul_pos_of_neg_of_neg (neg_neg_of_pos F.flipScale_pos) h₁, h₂⟩
  · refine ⟨OMA.Aux_mo_274979.model, (1, 1), (-1, -1), (-1, 1), ?_⟩
    norm_num [OMA.Aux_mo_274979.model, OMA.S_mo_274979.pair]
