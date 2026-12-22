import OMAStatements.S_arxiv_2004_06768
import Mathlib

-- ID: arxiv-2004.06768
-- UTC: 2026-12-22T14:00:05Z
-- Source: 307ae60be21d72c872528239b158aeddfc986066
-- Model: GPT-6

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_06768.main := by
  intro d _
  have h3 : (∑ p ∈ d.divisorsAntidiagonal, (p.1 : ℤ) ^ 3) =
      (ArithmeticFunction.sigma 3 d : ℤ) := by
    rw [Nat.sum_divisorsAntidiagonal (fun a _ => (a : ℤ) ^ 3), ArithmeticFunction.sigma_apply]
    push_cast
    rfl
  have h1 : (∑ p ∈ d.divisorsAntidiagonal, (p.2 : ℤ)) =
      (ArithmeticFunction.sigma 1 d : ℤ) := by
    rw [Nat.sum_divisorsAntidiagonal' (fun _ b => (b : ℤ)), ArithmeticFunction.sigma_apply]
    simp
  rw [← h3, ← h1, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro p hp
  have h : (p.1 : ℤ) * p.2 = d := by
    exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hp).1
  rw [← h]
  ring
