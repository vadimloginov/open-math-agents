import OMAStatements.S_mo_343431
import Mathlib
-- ID: mo-343431
-- UTC: 2026-12-22T16:09:50Z
-- Source: 96c7b76d2a025a2fcaa786c9a877ab4a843c6f5e
-- Model: GPT-6

-- This proves the first conjunct. The existence of a left-right
-- factorization for every scheme morphism remains unresolved.
-- On component n, the ideal (2) has nilpotence index n+1.
-- The coproduct retains the lifting property but has no uniform exponent.
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_343431
open AlgebraicGeometry.Scheme.IdealSheafData

theorem OMA.partial_1 :
    ∃ (X Y : Scheme.{0}) (i : X ⟶ Y), leftClass i ∧ ¬ nilpotentImmersions i := by
  have examples (n : ℕ) : ∃ (A B : Scheme.{0}) (f : A ⟶ B),
      nilpotentImmersions f ∧ ∃ U : B.affineOpens, (f.ker.ideal U)^n ≠ ⊥ := by
    let R := CommRingCat.of (ZMod (2^(n+1)))
    let B := Spec R
    let e := (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv
    let a : Γ(B, ⊤) := e.symm 2
    let I : B.IdealSheafData := ofIdealTop (Ideal.span {a})
    have hI : I.ideal ⟨⊤, isAffineOpen_top B⟩ = Ideal.span {a} := by simp [I]
    refine ⟨_, B, I.subschemeι, ⟨inferInstance, n+1, ?_⟩, ⟨⊤, isAffineOpen_top B⟩, ?_⟩
    · have h : I^(n+1) = ⊥ := by
        apply Scheme.IdealSheafData.ext_of_isAffine
        change (I.ideal _)^(n+1) = ⊥
        rw [hI, Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot]
        apply e.injective
        rw [map_pow, map_zero, show e a = 2 from e.apply_symm_apply _]
        change (2 : ZMod (2^(n+1)))^(n+1) = 0
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using (ZMod.natCast_eq_zero_iff (2^(n+1)) (2^(n+1))).mpr (dvd_refl _)
      intro U
      rw [ker_subschemeι]
      exact congrArg (fun J : B.IdealSheafData => J.ideal U) h
    · rw [ker_subschemeι, hI, Ideal.span_singleton_pow, Ne, Ideal.span_singleton_eq_bot]
      intro h
      have hh := congrArg e h
      rw [map_pow, map_zero, show e a = 2 from e.apply_symm_apply _] at hh
      have hd : 2^(n+1) ∣ (2:ℕ)^n := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using hh)
      exact (Nat.not_succ_le_self n) ((Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hd)
  choose A B f hf using examples
  refine ⟨_, _, Limits.Sigma.map f, ?_, ?_⟩
  · intro X Y p hp
    let : ∀ i, HasLiftingProperty (f i) p := fun i => hp _ (hf i).1
    infer_instance
  rintro ⟨hi, n, hn⟩
  obtain ⟨W, hw⟩ := (hf n).2
  have pb : IsPullback (f n) (Sigma.ι A n) (Sigma.ι B n) (Limits.Sigma.map f) := by
    apply IsOpenImmersion.isPullback _ _ _ _ (by simp)
    ext x
    obtain ⟨⟨j,y⟩,rfl⟩ := (sigmaMk A).surjective x
    rw [sigmaMk_mk]
    change (∃ z, Sigma.ι B n z = (Limits.Sigma.map f) (Sigma.ι A j y)) ↔ ∃ z, Sigma.ι A n z = Sigma.ι A j y
    rw [← Scheme.Hom.comp_apply, Limits.Sigma.ι_map, Scheme.Hom.comp_apply]
    constructor
    · rintro ⟨z,h⟩
      have eq := congrArg Sigma.fst ((sigmaι_eq_iff _ _ _ _ _).mp h)
      change n = j at eq
      subst j
      exact ⟨y,rfl⟩
    · rintro ⟨z,h⟩
      have eq := congrArg Sigma.fst ((sigmaι_eq_iff _ _ _ _ _).mp h)
      change n = j at eq
      subst j
      exact ⟨_,rfl⟩
  apply hw
  rw [Scheme.ker_ideal_of_isPullback_of_isOpenImmersion _ _ _ _ pb]
  apply bot_unique
  refine (Ideal.le_comap_pow _ _).trans ?_
  rw [hn]
  exact le_of_eq (Ideal.comap_bot_of_injective _ (ConcreteCategory.bijective_of_isIso ((Sigma.ι B n).appIso W).inv).1)
