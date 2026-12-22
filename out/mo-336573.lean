import OMAStatements.S_mo_336573
import Mathlib

-- ID: mo-336573
-- UTC: 2026-12-22T16:51:55Z
-- SHA: 5413a6b90328c81e9323d1c5dd3fb9419b835e47
-- Local statement: 362d1650521cf418eb4928dc2565d5cd73be064b
-- Model: GPT-6

open OMA.S_mo_336573 Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_336573.main) := by
  intro claim
  obtain ⟨a, b, eq⟩ := claim 1 1 (by decide) (by decide) 1
  have top : topQuotient 1 1 = k + h := by
    norm_num [topQuotient, Finset.sum_range_succ, Nat.choose]
    ring
  rw [top] at eq
  have e := congrArg (Polynomial.eval (0 : Polynomial ℤ)) eq
  norm_num [k, h, eval_sub, eval_add, eval_mul, eval_pow] at e
  have hc := congrArg (fun p : Polynomial ℤ => p.coeff 1) e
  norm_num [coeff_X_pow_mul'] at hc
