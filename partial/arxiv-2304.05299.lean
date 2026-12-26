import Mathlib
-- ID: arxiv-2304.05299
-- UTC: 2026-12-26T11:56:04Z
-- SHA: 147d12385680cddf0de6b340b9d8310a21a8cf57
-- Model: GPT-6
-- Strict sparsity for nontrivial vertex sets in a decompletion.
-- The integral and its equivalence with Martin sequence equality remain open here.
open Finset
theorem OMA.partial_1 {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (G : E → V × V)
    (deg : ∀ v : V, (univ.filter (fun e => (G e).1 = v)).card +
      (univ.filter (fun e => (G e).2 = v)).card = 4)
    (cuts : ∀ S : Finset V, S.Nonempty → S ≠ univ →
      let cut := (univ.filter (fun e =>
        ((G e).1 ∈ S ∧ (G e).2 ∉ S) ∨ ((G e).2 ∈ S ∧ (G e).1 ∉ S))).card
      4 ≤ cut ∧ (cut = 4 → S.card = 1 ∨ S.card + 1 = Fintype.card V))
    (S : Finset V) (lo : 2 ≤ S.card) (hi : S.card + 2 ≤ Fintype.card V) :
    (univ.filter (fun e => (G e).1 ∈ S ∧ (G e).2 ∈ S)).card + 3 ≤ 2 * S.card := by
  have hc := cuts S (card_pos.mp (by omega)) (by
    intro h
    rw [h, card_univ] at hi
    omega)
  dsimp only at hc
  have hd := sum_congr (s₁ := S) rfl (fun v _ => deg v)
  rw [sum_add_distrib, sum_card_fiberwise_eq_card_filter univ S (fun e => (G e).1),
    sum_card_fiberwise_eq_card_filter univ S (fun e => (G e).2), sum_const, smul_eq_mul] at hd
  have count :
      (univ.filter (fun e => (G e).1 ∈ S)).card +
      (univ.filter (fun e => (G e).2 ∈ S)).card =
      2 * (univ.filter (fun e => (G e).1 ∈ S ∧ (G e).2 ∈ S)).card +
      (univ.filter (fun e =>
        ((G e).1 ∈ S ∧ (G e).2 ∉ S) ∨ ((G e).2 ∈ S ∧ (G e).1 ∉ S))).card := by
    simp only [card_filter, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    by_cases h : (G e).1 ∈ S <;> by_cases k : (G e).2 ∈ S <;> simp [h,k]
  omega
