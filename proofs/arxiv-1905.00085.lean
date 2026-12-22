import OMAStatements.S_arxiv_1905_00085
import Mathlib

-- ID: arxiv-1905.00085
-- UTC: 2026-12-22T13:51:14Z
-- Source: 2758998b75192d9685240d1e0714ce275133deb7
-- Model: GPT-6

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_00085.main := by
  intro n κ
  rw [sub_add_cancel, sq, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  exact sub_self _
