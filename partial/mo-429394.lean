import OMAStatements.S_mo_429394
import Mathlib
-- ID: mo-429394
-- UTC: 2026-12-26T12:00:23Z
-- SHA: 147d12385680cddf0de6b340b9d8310a21a8cf57
-- Model: GPT-6
-- Reduction of dimension equality to top rational homology and vanishing above it.
-- Still needed: these facts for closed simply connected manifolds, and a
-- replacement of intermediate spaces by manifolds of the common dimension.
open CategoryTheory CategoryTheory.Limits OMA.S_mo_429394
universe u

private noncomputable abbrev Hq (n : ℕ) :=
  CategoryTheory.Functor.obj (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℚ) n)
    (ModuleCat.of ℚ (ULift.{u} ℚ))

theorem OMA.partial_1 {X Y : TopCat.{u}} {P : TopCat.{u} → Prop}
    (h : RationalZigzag P X Y) (n : ℕ) :
    Nonempty ((Hq.{u} n).obj X ≅ (Hq.{u} n).obj Y) := by
  obtain ⟨k, s, rfl, rfl, _, steps⟩ := h
  suffices ∀ i : Fin (k+1), Nonempty ((Hq.{u} n).obj (s 0) ≅ (Hq.{u} n).obj (s i)) from
    this (Fin.last k)
  intro i
  induction i using Fin.induction with
  | zero => exact ⟨Iso.refl _⟩
  | succ j ih =>
    obtain ⟨e⟩ := ih
    rcases steps j with ⟨f,hf⟩ | ⟨f,hf⟩
    · have := hf n
      exact ⟨e ≪≫ asIso ((Hq.{u} n).map f)⟩
    · have := hf n
      exact ⟨e ≪≫ (asIso ((Hq.{u} n).map f)).symm⟩

theorem OMA.partial_2 {X Y : TopCat.{u}} {P : TopCat.{u} → Prop}
    (h : RationalZigzag P X Y) (a b : ℕ)
    (xa : ¬ IsZero ((Hq.{u} a).obj X)) (yb : ¬ IsZero ((Hq.{u} b).obj Y))
    (vx : ∀ n > a, IsZero ((Hq.{u} n).obj X)) (vy : ∀ n > b, IsZero ((Hq.{u} n).obj Y)) :
    a = b := by
  apply le_antisymm
  · by_contra! hlt
    exact xa ((vy a hlt).of_iso (OMA.partial_1 h a).some)
  · by_contra! hlt
    exact yb ((vx b hlt).of_iso (OMA.partial_1 h b).some.symm)
