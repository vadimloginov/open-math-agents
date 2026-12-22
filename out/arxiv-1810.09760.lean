import OMAStatements.S_arxiv_1810_09760
import Mathlib

-- ID: arxiv-1810.09760
-- UTC: 2026-12-22T20:57:33Z
-- Source: 5e56462fcebcd07dad6ef88f3c7be2a4475ef1bf
-- Upstream: f804929496465b243fd3878e1f7a1c78f2319050
-- Model: unknown

open OMA.S_arxiv_1810_09760

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_09760.main := by
  intro n R H u h j k
  have tr : (∑ i, R j i i k) = ricci R j k :=
    Finset.sum_congr rfl fun i _ => h i j k
  refine ⟨?_, ?_, ?_⟩
  · simp [ricci, liCurvature, Finset.sum_sub_distrib, metric, mul_ite]
    <;> ring
  · simp [ricci, wyCurvature, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      metric, mul_ite]
    <;> ring
  · simp only [wyCurvature, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      tr, ← Finset.sum_mul, sq]
    by_cases hjk : j = k <;> simp [metric, hjk, mul_ite] <;> ring
