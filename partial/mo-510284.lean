import OMAStatements.S_mo_510284
import OMAReductions.R_mo_510284_R1
-- ID: mo-510284
-- UTC: 2026-12-26T18:42:13Z
-- SHA: 2759daa00a3c728410e75f9822c64b70823d90ec
-- Model: GPT-6
-- It remains to construct such separated tiled boxes for arbitrary n.
-- A is any lower bound on the area of a positive tiled rectangle.
open OMA.S_mo_510284 RectangleFrontier

theorem OMA.partial_1 {n A : ℕ} (p : Finset Cell) (hp : IsPolyomino p)
    (w h : Fin n → ℕ)
    (lower : ∀ a b : ℕ, 0 < a → a ≤ b → Tiles p (rectangle (a,b)) → A ≤ a*b)
    (boxes : ∀ i, 0 < w i ∧ w i ≤ h i ∧ Tiles p (rectangle (w i,h i)))
    (sep : ∀ i j, i < j → w i * h j < A) :
    ∃ rects : Finset (ℕ × ℕ), IsPolyomino p ∧ rects.card = n ∧
      (∀ r ∈ rects, Irreducible p r) ∧
      ∀ r ∈ rects, ∀ s ∈ rects, r ≠ s → ¬ Tiles (rectangle r) (rectangle s) := by
  classical
  choose r hr hw hh using fun i =>
    minimal_below (boxes i).1 (boxes i).2.1 (boxes i).2.2
  have distinct (i j : Fin n) (lt : i < j) : r i ≠ r j := by
    intro e
    have hi := hr i
    have hj := hh j
    rw [← e] at hj
    exact (sep i j lt).not_ge ((lower _ _ hi.1 hi.2.1 hi.2.2.1).trans
      (Nat.mul_le_mul (hw i) hj))
  have inj : Function.Injective r := by
    intro i j e
    exact le_antisymm (le_of_not_gt fun g => distinct j i g e.symm)
      (le_of_not_gt fun g => distinct i j g e)
  refine ⟨Finset.univ.image r, hp, by rw [Finset.card_image_of_injective _ inj]; simp, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact hr i
  · intro a ha b hb ne t
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    have u := hr i
    have v := hr j
    have fit := rect_fits u.1 u.2.1 v.1 v.2.1 t
    exact v.2.2.2 _ u.1 u.2.1 fit.1 fit.2 ne u.2.2.1
