import OMAStatements.S_arxiv_2003_09162
import Mathlib
-- ID: arxiv-2003.09162
-- UTC: 2026-12-26T12:12:18Z
-- SHA: 244683e63c9f51d373e2676af389f06b4cd5d0b9
-- Model: GPT-6
-- The unrestricted case still needs control of vertices of degree above six
-- and graphs with fewer than five low-degree vertices.
open Finset
theorem OMA.partial_1 {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V)
    (hmax : ∀ v, #{e | tail e = v} + #{e | head e = v} ≤ 6)
    (hlow : 5 ≤ #{v | #{e | tail e = v} + #{e | head e = v} ≤ 3}) :
    Fintype.card E ≤ 3 * Fintype.card V - 8 := by
  have count (f : E → V) : ∑ v : V, #{e | f e = v} = Fintype.card E := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    simp
  have h := Finset.sum_le_sum (s := (univ : Finset V))
    (fun v _ => show #{e | tail e = v} + #{e | head e = v} +
      (if #{e | tail e = v} + #{e | head e = v} ≤ 3 then 3 else 0) ≤ 6 from by
        specialize hmax v
        split <;> omega)
  simp only [sum_add_distrib, count, ← sum_filter, sum_const, smul_eq_mul, card_univ] at h
  omega
#print axioms OMA.partial_1
