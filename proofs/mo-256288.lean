import OMAStatements.S_mo_256288
import Mathlib

-- Problem: mo-256288
-- Upstream: https://mathoverflow.net/questions/256288
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open AlgebraicGeometry CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_256288.main := by
  refine ⟨fun R => Module.Flat.torsion_eq_bot, ?_⟩
  let φ : CommRingCat.of ℤ ⟶ CommRingCat.of (Fin 2 → ℤ) := CommRingCat.ofHom (algebraMap ℤ (Fin 2 → ℤ))
  have hφ : φ.hom.Etale := by
    rw [RingHom.Etale]
    exact (inferInstance : Algebra.Etale ℤ (Fin 2 → ℤ))
  refine ⟨Spec (CommRingCat.of ℤ), Spec (CommRingCat.of (Fin 2 → ℤ)), Spec.map φ, inferInstance,
    ?_, ?_, ?_⟩
  · exact (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hφ
  · intro h
    have hi := (Spec.map φ).isOpenEmbedding.injective
    let P : Fin 2 → PrimeSpectrum (Fin 2 → ℤ) := fun i =>
      PrimeSpectrum.comap (Pi.evalRingHom (fun _ : Fin 2 => ℤ) i) ⟨⊥, Ideal.isPrime_bot⟩
    have hne : P 0 ≠ P 1 := by
      intro h
      have h1 : (Pi.single 1 1 : Fin 2 → ℤ) ∈ (P 0).asIdeal := by
        simp [P, PrimeSpectrum.comap_asIdeal]
      rw [h] at h1
      simp [P, PrimeSpectrum.comap_asIdeal] at h1
    apply hne
    apply hi
    apply PrimeSpectrum.ext
    ext x
    simp only [P, Spec.map_base, φ]
    change x ∈ (PrimeSpectrum.comap (algebraMap ℤ (Fin 2 → ℤ)) _).asIdeal ↔
      x ∈ (PrimeSpectrum.comap (algebraMap ℤ (Fin 2 → ℤ)) _).asIdeal
    simp [PrimeSpectrum.comap_asIdeal]
  · let e := Scheme.ΓSpecIso (CommRingCat.of (Fin 2 → ℤ))
    refine ⟨e.inv (Pi.single 0 1), e.inv (Pi.single 1 1), ?_, ?_, ?_⟩
    · intro h
      have := congrArg e.hom h
      simp at this
    · intro h
      have := congrArg e.hom h
      simp at this
    · rw [← map_mul]
      have h0 : (Pi.single 0 1 : Fin 2 → ℤ) * Pi.single 1 1 = 0 := by
        ext i; fin_cases i <;> simp
      rw [h0, map_zero]
