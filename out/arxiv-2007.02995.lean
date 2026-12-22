import OMAStatements.S_arxiv_2007_02995
import Mathlib

-- ID: arxiv-2007.02995
-- UTC: 2026-12-22T15:08:05Z
-- SHA: 948becabfc6e3fdde949960634cfd753488df232
-- Model: GPT-6

open OMA.S_arxiv_2007_02995

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_02995.main := by
  intro i
  rintro ⟨c, hc, h⟩
  have he := Finset.sum_erase_add _ (fun j => c j • intersectionVector j)
    (Finset.mem_univ i)
  rw [← h, Fin.sum_univ_succ] at he
  have h0 := congrFun he 0
  have h1 := congrFun he 1
  have h2 := congrFun he 2
  have h3 := congrFun he 3
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Pi.add_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul] at h0 h1 h2 h3
  fin_cases i
  all_goals
    simp [intersectionVector] at h0 h1 h2 h3
  all_goals linarith! [hc 0, hc 1, hc 2, hc 3, hc 4]
