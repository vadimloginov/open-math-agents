import OMAStatements.S_mo_199830
import Mathlib

-- mo-199830
-- UTC: 2026-12-22T12:00:50Z
-- Source: 9f43de70d05b661b8bda68b2379f2efa70546d2a
-- Model: GPT-6
-- A product constant on X suffices. Translate one nonconstant factor.
-- It remains to derive such a product from the unbounded component counts.
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits OMA.S_mo_199830
open scoped MonObj

theorem OMA.partial_1 {k : Type} [Field k] {n : ℕ} {C : Fin n → Space k}
    {X : Space k} (f : ∀ i, X ⟶ C i)
    (G : CommGrp (Space k)) (g : ∀ i, C i ⟶ G.X)
    (hs : IsSeparated G.X.hom) (hq : QuasiCompact G.X.hom)
    (hm : Smooth G.X.hom) (hd : 0 < topologicalKrullDim G.X.left)
    (i : Fin n) (x y : Point k ⟶ C i) (hne : x ≫ g i ≠ y ≫ g i)
    (a : Point k ⟶ G.X)
    (h : (∏ j, f j ≫ g j) = (Over.homMk X.hom : X ⟶ Point k) ≫ a) :
    GroupRelation f := by
  let t (Z : Space k) : Z ⟶ Point k := Over.homMk Z.hom
  have ht {Z W : Space k} (b : Z ⟶ W) : b ≫ t W = t Z := by
    apply Over.OverMorphism.ext
    exact Over.w b
  let c (j : Fin n) : C j ⟶ G.X := if j = i then t (C j) ≫ a⁻¹ else 1
  refine ⟨G, fun j => g j * c j, hs, hq, hm, hd, ⟨i, x, y, ?_⟩, ?_⟩
  · simp only [MonObj.comp_mul, c, if_pos rfl, ← Category.assoc, ht]
    exact fun e => hne (mul_right_cancel e)
  · simp only [MonObj.comp_mul, Finset.prod_mul_distrib]
    rw [h, Finset.prod_eq_single i]
    · simp only [c, if_pos rfl, ← Category.assoc, ht]
      change (t X ≫ a) * (t X ≫ a⁻¹) = 1
      rw [← MonObj.comp_mul, mul_inv_cancel, MonObj.comp_one]
    · intro j _ hj
      simp [c, hj]
    · simp

-- In particular, two products agreeing up to a constant suffice whenever
-- the ratio on some coordinate distinguishes two rational points.
theorem OMA.partial_2 {k : Type} [Field k] {n : ℕ} {C : Fin n → Space k}
    {X : Space k} (f : ∀ i, X ⟶ C i)
    (G : CommGrp (Space k)) (g b : ∀ i, C i ⟶ G.X)
    (hs : IsSeparated G.X.hom) (hq : QuasiCompact G.X.hom)
    (hm : Smooth G.X.hom) (hd : 0 < topologicalKrullDim G.X.left)
    (i : Fin n) (x y : Point k ⟶ C i)
    (hne : (x ≫ g i) / (x ≫ b i) ≠ (y ≫ g i) / (y ≫ b i))
    (a : Point k ⟶ G.X)
    (h : (∏ j, f j ≫ g j) =
      ((Over.homMk X.hom : X ⟶ Point k) ≫ a) * (∏ j, f j ≫ b j)) :
    GroupRelation f := by
  have divComp {V W : Space k} (r : V ⟶ W) (s t : W ⟶ G.X) :
      r ≫ (s / t) = (r ≫ s) / (r ≫ t) := by
    refine mul_right_cancel (show (r ≫ (s / t)) * (r ≫ t) = ((r ≫ s) / (r ≫ t)) * (r ≫ t) from ?_)
    rw [div_mul_cancel, ← MonObj.comp_mul, div_mul_cancel]
  apply OMA.partial_1 f G (fun j => g j / b j) hs hq hm hd i x y _ a
  · simp only [divComp, Finset.prod_div_distrib, h, mul_div_cancel_right]
  · simpa only [divComp] using hne
