import OMAStatements.S_mo_442420
import Mathlib

-- ID: mo-442420
-- UTC: 2026-12-26T19:28:09Z
-- SHA: b4682168121290768e175373b319f6c8b753a229
-- Model: GPT-6
-- Taking a maximum with a pullback works even for non-injective maps.
-- The missing case is a comparable pair with no map separating two norm gaps.

open scoped TensorProduct
open OMA.S_mo_442420

variable {A B : Type} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  {p q : A ⊗[ℂ] B → ℝ}

theorem OMA.partial_1 (hp : IsCStarNorm A B p) (x : A ⊗[ℂ] B) : 0 ≤ p x := by
  have hz := hp.2.2.1 0 x
  simp at hz
  have hn := hp.2.2.1 (-1) x
  simp at hn
  have ht := hp.2.1 x (-x)
  rw [add_neg_cancel, hz, hn] at ht
  linarith

theorem OMA.partial_2 (hp : IsCStarNorm A B p) (hq : IsCStarNorm A B q)
    (f : (A ⊗[ℂ] B) →⋆ₙₐ[ℂ] (A ⊗[ℂ] B)) :
    IsCStarNorm A B (fun x => max (p x) (q (f x))) := by
  refine ⟨fun x hx => hp.1 x (le_antisymm ((le_max_left _ _).trans hx.le)
    (OMA.partial_1 hp x)), ?_, ?_, ?_, ?_⟩
  · intro x y
    dsimp only
    rw [map_add]
    exact max_le ((hp.2.1 x y).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((hq.2.1 _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
  · intro c x
    dsimp only
    rw [map_smul, hp.2.2.1, hq.2.2.1, mul_max_of_nonneg _ _ (norm_nonneg c)]
  · intro x y
    dsimp only
    rw [map_mul]
    exact max_le ((hp.2.2.2.1 x y).trans (mul_le_mul (le_max_left _ _) (le_max_left _ _)
      (OMA.partial_1 hp y) ((OMA.partial_1 hp x).trans (le_max_left _ _))))
      ((hq.2.2.2.1 _ _).trans (mul_le_mul (le_max_right _ _) (le_max_right _ _)
      (OMA.partial_1 hq _) ((OMA.partial_1 hq _).trans (le_max_right _ _))))
  · intro x
    dsimp only
    rw [map_mul, map_star, hp.2.2.2.2, hq.2.2.2.2]
    rcases le_total (p x) (q (f x)) with h | h
    · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ (OMA.partial_1 hp x) h 2)]
    · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ (OMA.partial_1 hq _) h 2)]

theorem OMA.partial_3 (hp : IsCStarNorm A B p) (hq : IsCStarNorm A B q)
    (f : (A ⊗[ℂ] B) →⋆ₙₐ[ℂ] (A ⊗[ℂ] B))
    (x y : A ⊗[ℂ] B) (hx : p x < q (f x))
    (hy : max (p y) (q (f y)) ≠ q y) (hne : p ≠ q) :
    ∃ a b c : A ⊗[ℂ] B → ℝ, IsCStarNorm A B a ∧ IsCStarNorm A B b ∧
      IsCStarNorm A B c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨p, q, _, hp, hq, OMA.partial_2 hp hq f, hne, ?_, ?_⟩
  · exact fun h => (hx.trans_le (le_max_right _ _)).ne (congrFun h x)
  · exact fun h => hy (congrFun h.symm y)
