import OMAStatements.S_arxiv_1806_00267
import Mathlib

-- ID: arxiv-1806.00267
-- UTC: 2026-12-22T15:20:23Z
-- SHA: 06cd78a1dc1153427d8c0715c78b447c583eda0a
-- Model: GPT-6

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_00267.main := by
  intro a b c d
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;>
    simp [OMA.S_arxiv_1806_00267.quartics] <;> ring
