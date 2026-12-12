import OMAStatements.S_mo_230380
import Mathlib

-- Problem: mo-230380
-- Upstream: https://mathoverflow.net/questions/230380
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_230380.main := by
  intro C D _ _ _ F _ _ h
  have hs : F.EssSurj := by
    constructor
    intro Y
    obtain ⟨X, ⟨s⟩⟩ := h Y
    let p := F.preimage (s.r ≫ s.i)
    have hp : F.map p = s.r ≫ s.i := F.map_preimage _
    have hid : p ≫ p = p := by
      apply F.map_injective
      rw [F.map_comp, hp, Category.assoc, s.retract_assoc]
    obtain ⟨Z, i, e, hi, he⟩ := IsIdempotentComplete.idempotents_split X p hid
    have a : F.map i ≫ F.map e = 𝟙 _ := by rw [← F.map_comp, hi, F.map_id]
    have b : F.map e ≫ F.map i = s.r ≫ s.i := by rw [← F.map_comp, he, hp]
    refine ⟨Z, ⟨⟨F.map i ≫ s.r, s.i ≫ F.map e, ?_, ?_⟩⟩⟩
    · rw [Category.assoc, ← Category.assoc s.r, ← b, Category.assoc, a,
        Category.comp_id, a]
    · rw [Category.assoc, ← Category.assoc (F.map e), b, Category.assoc,
        s.retract, Category.comp_id, s.retract]
  exact ⟨hs, { essSurj := hs }⟩
