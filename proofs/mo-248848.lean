import OMAStatements.S_mo_248848
import Mathlib

-- Problem: mo-248848
-- Upstream: https://mathoverflow.net/questions/248848
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_248848.main := by
  intro Γ V C0 C1 C2 _ _ _ _ _ _ _ _ _ i d0 d1 hi hd _ inj ex0 ex1 ac
  have zero (v : V) : d0 (i v) = 0 := (ex0 _).mpr ⟨v, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c
    constructor
    · rintro ⟨hc, h⟩
      obtain ⟨v, rfl⟩ := (ex0 c).mp h
      exact ⟨v, fun g => inj ((hi g v).trans (hc g)), rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨fun g => by rw [← hi, hv], zero v⟩
  · intro α ha h
    obtain ⟨f, rfl⟩ := (ex1 α).mp h
    have lifts (g : Γ) : ∃ v, i v = g • f - f := by
      apply (ex0 _).mp
      rw [map_sub, hd, ha, sub_self]
    choose z hz using lifts
    refine ⟨z, ?_, f, rfl, hz⟩
    intro g k
    apply inj
    rw [map_add, hi, hz, hz, hz, mul_smul, smul_sub]
    abel
  · intro z hz
    obtain ⟨f, hf⟩ := ac (fun g => i (z g)) (by
      intro g k
      change i (z (g * k)) = g • i (z k) + i (z g)
      rw [hz g k, map_add, hi])
    refine ⟨d0 f, ?_, (ex1 _).mpr ⟨f, rfl⟩, f, rfl, hf⟩
    intro g
    apply sub_eq_zero.mp
    rw [← hd, ← map_sub, ← hf g]
    exact zero _
  · rintro _ _ z w ⟨f, rfl, hf⟩ ⟨k, rfl, hk⟩
    refine ⟨f + k, map_add d0 f k, ?_⟩
    intro g
    rw [map_add, hf, hk, smul_add]
    abel
  · rintro _ _ z w ⟨f, rfl, hf⟩ ⟨k, rfl, hk⟩
    constructor
    · rintro ⟨c, hc, h⟩
      obtain ⟨v, hv⟩ := (ex0 (f - k - c)).mp (by rw [map_sub, map_sub, h, sub_self])
      refine ⟨v, ?_⟩
      intro g
      apply inj
      rw [map_sub, map_sub, hi, hv, hf, hk, smul_sub, smul_sub, hc]
      abel
    · rintro ⟨v, hv⟩
      refine ⟨f - k - i v, ?_, by rw [map_sub, map_sub, zero, sub_zero]⟩
      intro g
      have h := congrArg i (hv g)
      change i (z g - w g) = i (g • v - v) at h
      rw [map_sub, map_sub, hi, hf, hk] at h
      rw [smul_sub, smul_sub]
      exact sub_eq_zero.mp (by linear_combination (norm := abel) h)
