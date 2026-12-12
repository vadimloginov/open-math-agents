import OMAStatements.S_mo_435381
import Mathlib

-- Problem: mo-435381
-- Upstream: https://mathoverflow.net/questions/435381
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_435381

theorem OMA.solution : type_of% @OMA.S_mo_435381.main := by
  classical
  have common : ∀ a b : Cond, a.stem = b.stem →
      ∃ c : Cond, c.stem = a.stem ∧ le c a ∧ le c b := by
    intro a b hab
    let nextArg (s : NonemptyStr) : NonemptyStr :=
      ⟨s.val ++ (a.ext s).val, by simp [s.property]⟩
    let g (s : NonemptyStr) : NonemptyStr :=
      if a.ext s = b.ext s then a.ext s else
        ⟨(a.ext s).val ++ (b.ext (nextArg s)).val, by simp [(a.ext s).property]⟩
    have hg : ∀ s t, (s, t) ∈ a.stem → g s = t := by
      intro s t h
      have ha := a.extends_stem s t h
      have hb := b.extends_stem s t (hab ▸ h)
      exact (if_pos (ha.trans hb.symm)).trans ha
    refine ⟨⟨a.stem, g, hg⟩, rfl, ⟨fun _ h => h, ?_⟩, ⟨?_, ?_⟩⟩
    · intro s
      by_cases h : a.ext s = b.ext s
      · exact ⟨[], [], by simp [g, h]⟩
      · exact ⟨[], (b.ext (nextArg s)).val, by simp [g, h]⟩
    · exact hab.ge
    · intro s
      by_cases h : a.ext s = b.ext s
      · exact ⟨[], [], by simp [g, h]⟩
      · exact ⟨(a.ext s).val, [], by simp [g, h, nextArg]⟩
  refine ⟨?_, ?_, common, ?_⟩
  · intro c
    exact ⟨fun _ h => h, fun s => ⟨[], [], by simp⟩⟩
  · intro a b c hab hbc
    refine ⟨hbc.1.trans hab.1, ?_⟩
    intro s
    obtain ⟨u, v, hu⟩ := hab.2 s
    obtain ⟨w, z, hw⟩ := hbc.2 ⟨s.val ++ u, by simp [s.property]⟩
    refine ⟨u ++ w, z ++ v, ?_⟩
    rw [hu, hw]
    simp [List.append_assoc]
  · obtain ⟨f, hf⟩ := Countable.exists_injective_nat (Finset (NonemptyStr × NonemptyStr))
    refine ⟨fun c => f c.stem, ?_⟩
    intro a b h
    obtain ⟨c, _, ha, hb⟩ := common a b (hf h)
    exact ⟨c, ha, hb⟩
