import OMAStatements.S_mo_161032
import Mathlib

-- Problem: mo-161032
-- Upstream: https://mathoverflow.net/questions/161032
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_161032.main := by
  intro T D R
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α t
    constructor <;> exact ⟨fun h s hs x => h x s hs, fun h x s hs => h s hs x⟩
  · constructor
    · intro h t
      obtain ⟨s, hs, _⟩ := h (fun _ => True) t (fun _ _ => trivial)
      exact ⟨s, hs⟩
    · intro h φ t ht
      obtain ⟨s, hs⟩ := h t
      exact ⟨s, hs, ht s hs⟩
  · constructor
    · intro h t
      obtain ⟨s, hs, _⟩ := h (fun _ => True) t (fun _ _ => trivial)
      exact ⟨s, hs⟩
    · intro h φ t ht
      obtain ⟨s, hs⟩ := h t
      exact ⟨s, hs, ht s hs⟩
  · exact ⟨fun h a b c hab hbc => h (R a) a (fun _ hs => hs) b hab c hbc,
      fun h _ a ha b hab c hbc => ha c (h a b c hab hbc)⟩
  · exact ⟨fun h a b c hab hbc => h (fun s => R s c) c (fun _ hs => hs) b hbc a hab,
      fun h _ c hc b hbc a hab => hc a (h a b c hab hbc)⟩
  · constructor
    · intro h t a b ha hb
      exact h (R b) t ⟨b, hb, fun _ hs => hs⟩ a ha
    · rintro h φ t ⟨a, ha, ga⟩ b hb
      obtain ⟨c, hac, hbc⟩ := h t a b ha hb
      exact ⟨c, hbc, ga c hac⟩
  · constructor
    · intro h t a b ha hb
      exact h (fun s => R s b) t ⟨b, hb, fun _ hs => hs⟩ a ha
    · rintro h φ t ⟨a, ha, ga⟩ b hb
      obtain ⟨c, hca, hcb⟩ := h t a b ha hb
      exact ⟨c, hcb, ga c hca⟩
