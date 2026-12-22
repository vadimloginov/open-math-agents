import OMAStatements.S_arxiv_1910_12161
import Mathlib
-- ID: arxiv-1910.12161
-- UTC: 2026-12-22T13:21:42Z
-- SHA: 4cc3f1405f57d81da551fcf9139cee1d0f539f7e
-- Model: GPT-6

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_12161.main := by
  intro p z hz
  simpa only [one_div] using (IsAlgClosed.splits p).eval_derivative_div_eval_of_ne_zero hz
