import OMAStatements.S_mo_67097
import Mathlib

-- ID: mo-67097
-- UTC: 2026-12-22T16:30:54Z
-- Source: cc905b98b7fb82eead4b561434ef1b9166f6fddb
-- Model: GPT-6
-- It remains to prove compactness for the global sections of the given quasi-affine scheme.

open TopologicalSpace PrimeSpectrum OMA.S_mo_67097

theorem OMA.partial_1 {k A : Type} [Field k] [CommRing A] (c : k →+* A) :
    NoetherianSpace (FiniteGenerationLocus c) ↔ IsCompact (FiniteGenerationLocus c) := by
  constructor
  · intro h
    exact (noetherianSpace_set_iff _).mp h _ Set.Subset.rfl
  intro hc
  let I := {f : A // ((algebraMap A (Localization.Away f)).comp c).FiniteType}
  let D : I → Set (PrimeSpectrum A) := fun f => basicOpen f.val
  have hn (f : I) : NoetherianSpace (D f) := by
    let := ((algebraMap A (Localization.Away f.val)).comp c).toAlgebra
    have : Algebra.FiniteType k (Localization.Away f.val) := f.property
    have := Algebra.FiniteType.isNoetherianRing k (Localization.Away f.val)
    change NoetherianSpace (basicOpen f.val : Set (PrimeSpectrum A))
    rw [← localization_away_comap_range (Localization.Away f.val) f.val]
    exact NoetherianSpace.range _ (continuous_comap _)
  have cover : FiniteGenerationLocus c ⊆ ⋃ f, D f := by
    rintro p ⟨_, f, _, hp, hf⟩
    exact Set.mem_iUnion.mpr ⟨⟨f, hf⟩, hp⟩
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover D (fun _ => isOpen_basicOpen) cover
  have : ∀ i : t, NoetherianSpace (D i.val) := fun i => hn i.val
  have := NoetherianSpace.iUnion (fun i : t => D i.val)
  apply NoetherianSpace.of_subset (W := ⋃ i : t, D i.val)
  simpa only [Set.iUnion_subtype] using ht
