import OMAStatements.S_arxiv_2005_01534
import Mathlib

-- ID: arxiv-2005.01534
-- UTC: 2026-12-22T15:16:38Z
-- SHA: fe09eb75d93b9b2166914c343d49cefb2c3089ca
-- Model: GPT-6

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_01534.main := by
  constructor
  · intro a b x y z t
    unfold OMA.S_arxiv_2005_01534.pencil
    ring
  intro x y z t _
  constructor
  · intro h
    have hx : x = 0 := by
      simpa [OMA.S_arxiv_2005_01534.pencil] using h 1 0
    subst x
    have hz := h 0 1
    simp [OMA.S_arxiv_2005_01534.pencil] at hz
    simp
    tauto
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) a b <;>
      simp [OMA.S_arxiv_2005_01534.pencil]
