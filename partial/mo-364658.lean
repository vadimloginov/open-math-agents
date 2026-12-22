import OMAStatements.S_mo_364658
import Mathlib

-- ID: mo-364658
-- UTC: 2026-12-22T20:32:50Z
-- Source: 4416130512ce4622e0e8015c6116092a01c316ae
-- Model: GPT-6
-- Properness extends the origin and supplies its reduction. It remains to construct
-- a normal proper flat model with geometrically integral special fibre, smooth
-- near that reduction.

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MonObj

theorem OMA.partial_1 (p : ℕ) [Fact p.Prime] (A : Over (Spec (.of ℚ_[p]))) [GrpObj A]
    (X : Scheme) (f : X ⟶ Spec (.of ℤ_[p])) (hf : IsProper f) :
    let generic := Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] ℚ_[p]))
    let closed := Spec.map (CommRingCat.ofHom (PadicInt.toZMod : ℤ_[p] →+* ZMod p))
    ∀ e : pullback f generic ≅ A.left, e.hom ≫ A.hom = pullback.snd f generic →
    ∃ s : Spec (.of ℤ_[p]) ⟶ X, s ≫ f = 𝟙 _ ∧
      η[A].left ≫ e.inv ≫ pullback.fst f generic = generic ≫ s ∧
      ∃ t : Spec (.of (ZMod p)) ⟶ pullback f closed,
        t ≫ pullback.fst f closed = closed ≫ s ∧ t ≫ pullback.snd f closed = 𝟙 _ := by
  intro generic closed e he
  have hw : η[A].left ≫ A.hom = 𝟙 _ := Over.w _
  let a := η[A].left ≫ e.inv ≫ pullback.fst f generic
  have h : CommSq a generic f (𝟙 _) := by
    constructor
    dsimp only [a]
    rw [Category.assoc, Category.assoc, pullback.condition, ← he,
      ← Category.assoc e.inv, e.inv_hom_id_assoc, ← Category.assoc, hw,
      Category.id_comp, Category.comp_id]
  let S : ValuativeCommSq f := ⟨ℤ_[p], ℚ_[p], a, 𝟙 _, h⟩
  rw [IsProper.eq_valuativeCriterion] at hf
  obtain ⟨u⟩ := hf.1.1.1 S
  let s : Spec (.of ℤ_[p]) ⟶ X := u.default.l
  have hs : s ≫ f = 𝟙 _ := u.default.fac_right
  refine ⟨s, hs, u.default.fac_left.symm, ?_⟩
  have hc : (closed ≫ s) ≫ f = 𝟙 _ ≫ closed := by rw [Category.assoc, hs]; simp
  exact ⟨pullback.lift _ _ hc, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩

-- The full conclusion follows for models with smooth special fibre.
open OMA.S_mo_364658 in
theorem OMA.partial_2 :
    ∀ (p : ℕ) [Fact p.Prime] (A : Over (Spec (.of ℚ_[p]))) [GrpObj A],
    IsProper A.hom → Smooth A.hom → GeometricallyIntegral A.hom →
    let generic := Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] ℚ_[p]))
    let closed := Spec.map (CommRingCat.ofHom (PadicInt.toZMod : ℤ_[p] →+* ZMod p))
    (∃ (X : Scheme) (f : X ⟶ Spec (.of ℤ_[p])), NormalModel X ∧
      IsProper f ∧ Flat f ∧ GeometricallyIntegral (pullback.snd f closed) ∧
      Smooth (pullback.snd f closed) ∧
      ∃ e : pullback f generic ≅ A.left, e.hom ≫ A.hom = pullback.snd f generic) →
    ∃ (X : Scheme) (f : X ⟶ Spec (.of ℤ_[p])), NormalModel X ∧
      IsProper f ∧ Flat f ∧ GeometricallyIntegral (pullback.snd f closed) ∧
      ∃ (e : pullback f generic ≅ A.left) (s : Spec (.of ℤ_[p]) ⟶ X),
        e.hom ≫ A.hom = pullback.snd f generic ∧ s ≫ f = 𝟙 _ ∧
        η[A].left ≫ e.inv ≫ pullback.fst f generic = generic ≫ s ∧
        ∃ (t : Spec (.of (ZMod p)) ⟶ pullback f closed),
          t ≫ pullback.fst f closed = closed ≫ s ∧ t ≫ pullback.snd f closed = 𝟙 _ ∧
          ∃ U : (pullback f closed).Opens, (∀ z, t z ∈ U) ∧
            Smooth (U.ι ≫ pullback.snd f closed) := by
  intro p hp A hA _ _ _ generic closed h
  obtain ⟨X, f, hn, hf, hflat, hi, hsm, e, he⟩ := h
  obtain ⟨s, hs, ho, t, ht, ht'⟩ := OMA.partial_1 p A X f hf e he
  refine ⟨X, f, hn, hf, hflat, hi, e, s, he, hs, ho, t, ht, ht', ⊤, ?_, ?_⟩
  · intro z
    trivial
  · infer_instance
