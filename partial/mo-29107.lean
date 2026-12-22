import Mathlib
-- ID: mo-29107
-- UTC: 2026-12-22T15:53:43Z
-- SHA: 409a4c16f63cd6b4d9ec5ef7868c5f8c41c83f78
-- Model: unknown

open AlgebraicGeometry CategoryTheory Limits

-- It remains to construct an etale pair violating this local affine factorization.
theorem OMA.partial_1
    (H : ∀ (J : Type) [SmallCategory J] (F : J ⥤ Scheme.{0}),
      (∀ ⦃i j : J⦄ (f : i ⟶ j), Etale (F.map f)) → HasColimit F)
    {X Y : Scheme.{0}} (f g : X ⟶ Y) [Etale f] [Etale g] (y : Y) :
    ∃ (U : Y.Opens) (A : Scheme.{0}) (p : U.toScheme ⟶ A),
      y ∈ U ∧ f ⁻¹ᵁ U = g ⁻¹ᵁ U ∧ IsAffine A ∧
      (∀ (T : Scheme.{0}) (a b : T ⟶ U.toScheme) (s : T ⟶ X),
        a ≫ U.ι = s ≫ f → b ≫ U.ι = s ≫ g → a ≫ p = b ≫ p) ∧
      ∀ (Z : Scheme.{0}) (k : Y ⟶ Z), f ≫ k = g ≫ k →
        ∃ d : A ⟶ Z, p ≫ d = U.ι ≫ k := by
  have : HasCoequalizer f g := by
    apply H _ (parallelPair f g)
    intro i j h
    change WalkingParallelPairHom i j at h
    cases h with
    | id i => change Etale (𝟙 ((parallelPair f g).obj i)); infer_instance
    | left => exact ‹Etale f›
    | right => exact ‹Etale g›
  let q := coequalizer.π f g
  have e : f ≫ q = g ≫ q := coequalizer.condition f g
  obtain ⟨V, hV, hy, _⟩ := exists_isAffineOpen_mem_and_subset
    (TopologicalSpace.Opens.mem_top (q y))
  refine ⟨q ⁻¹ᵁ V, V.toScheme, q ∣_ V, hy, ?_, hV, ?_, ?_⟩
  · rw [← Scheme.Hom.comp_preimage, e, Scheme.Hom.comp_preimage]
  · intro T a b s ha hb
    rw [← cancel_mono V.ι, Category.assoc, Category.assoc, morphismRestrict_ι,
      ← Category.assoc, ha, ← Category.assoc b, hb, Category.assoc, e, Category.assoc]
  · intro Z k hk
    refine ⟨V.ι ≫ coequalizer.desc k hk, ?_⟩
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc]
    exact congrArg (fun m => (q ⁻¹ᵁ V).ι ≫ m) (coequalizer.π_desc k hk)
