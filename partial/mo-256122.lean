import OMAStatements.S_mo_256122
import Mathlib
-- ID: mo-256122
-- UTC: 2026-12-26T17:39:39Z
-- SHA: 59d08b3af3ca1eb04aacd30409a3b28dbebafe09
-- Model: GPT-6
-- Distinct coordinate sets give distinct distances. This bounds the diagonal
-- from below but does not rule out arbitrarily large bricks in dimension four.
open OMA.S_mo_256122 Finset

theorem OMA.partial_1 {n : ℕ} {a : Fin n → ℕ} (h : IsEulerBrick n a) :
    Function.Injective (fun S : Finset (Fin n) => ∑ i ∈ S, a i ^ 2) := by
  intro S T he
  dsimp at he
  let f := fun i => a i ^ 2
  have aux (U V : Finset (Fin n)) (e : U.sum f = V.sum f) : U ⊆ V := by
    intro i hi
    by_contra hn
    have ep : (U \ V).sum f = (V \ U).sum f := by
      have l := sum_sdiff (f := f) (inter_subset_left : U ∩ V ⊆ U)
      have r := sum_sdiff (f := f) (inter_subset_right : U ∩ V ⊆ V)
      rw [show U \ (U ∩ V) = U \ V by ext; simp <;> tauto] at l
      rw [show V \ (U ∩ V) = V \ U by ext; simp <;> tauto] at r
      exact Nat.add_right_cancel (l.trans (e.trans r.symm))
    have pos : 0 < (U \ V).sum f :=
      sum_pos (fun j _ => pow_pos (h.1 j) _) ⟨i, mem_sdiff.mpr ⟨hi, hn⟩⟩
    obtain ⟨x, hx⟩ := h.2 (U \ V)
    obtain ⟨y, hy⟩ := h.2 ((U \ V) ∪ (V \ U))
    change (U \ V).sum f = x * x at hx
    change ((U \ V) ∪ (V \ U)).sum f = y * y at hy
    rw [sum_union (by rw [disjoint_left]; intro j hj hk; exact (mem_sdiff.mp hj).2 (mem_sdiff.mp hk).1), ← ep, hx, ← two_mul] at hy
    rw [hx] at pos
    have xp : x ≠ 0 := by intro z; simp [z] at pos
    have yp : y ≠ 0 := by intro z; simp [z, xp] at hy
    have g := congrArg (fun m : ℕ => m.factorization 2) hy
    simp [Nat.factorization_mul, xp, yp, Nat.prime_two.factorization] at g
    omega
  exact Subset.antisymm (aux S T he) (aux T S he.symm)
