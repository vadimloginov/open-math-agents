import OMAStatements.S_mo_431493
import Mathlib
-- ID: mo-431493
-- UTC: 2026-12-22T19:49:47Z
-- SHA: ae309a853b70a5cef0f7f03c0532acec03883e3d
-- Model: GPT-6
-- The positive-dimensional existence theorem and the comparison at
-- nonmaximal primes remain to be proved.
open OMA.S_mo_431493 IsLocalRing Filter
universe u
variable (R : Type u) [CommRing R] [IsLocalRing R]

theorem OMA.partial_1 (p : PrimeSpectrum R) (hp : p.asIdeal.IsMaximal)
    (e : ℕ) (h : HasMultiplicity R e) :
    HasMultiplicity (Localization.AtPrime p.asIdeal) e := by
  let f : R ≃+* Localization.AtPrime p.asIdeal :=
    (IsLocalization.atUnits R p.asIdeal.primeCompl (S := Localization.AtPrime p.asIdeal)
      (by
        intro x hx
        change x ∉ p.asIdeal at hx
        rw [eq_maximalIdeal hp] at hx
        exact notMem_maximalIdeal.mp hx)).toRingEquiv
  obtain ⟨d,P,hd,hP,he,ha⟩ := h
  refine ⟨d,P,hd.trans (ringKrullDim_eq_of_ringEquiv f),hP,he,?_⟩
  filter_upwards [ha] with n hn
  obtain ⟨l,hl,hl'⟩ := hn
  refine ⟨l,?_,hl'⟩
  rw [Module.length_quotient] at hl ⊢
  have hc := Order.coheight_orderIso f.idealComapOrderIso.symm (maximalIdeal R ^ n)
  rw [RingEquiv.idealComapOrderIso_symm_apply, Ideal.map_pow, map_ringEquiv_maximalIdeal] at hc
  exact hc.trans hl

theorem OMA.partial_2 [IsNoetherianRing R] [IsArtinianRing R] :
    ∃ e : ℕ, HasMultiplicity R e ∧ ∀ p : PrimeSpectrum R,
      ∃ ep : ℕ, HasMultiplicity (Localization.AtPrime p.asIdeal) ep ∧ ep ≤ e := by
  have hd := isArtinianRing_iff_krullDimLE_zero.mp (inferInstance : IsArtinianRing R)
  let e := (Module.length R R).toNat
  have he : HasMultiplicity R e := by
    refine ⟨0, Polynomial.C (e : ℚ), ?_, by simp, by simp, ?_⟩
    · simpa using (ringKrullDimZero_iff_ringKrullDim_eq_zero.mp hd).symm
    obtain ⟨k,hk⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal R).mp inferInstance
    filter_upwards [eventually_ge_atTop k] with n hn
    refine ⟨e,?_,by simp⟩
    rw [pow_eq_zero_of_le hn hk, Module.length_quotient]
    exact (Module.length_eq_coheight (R := R) (M := R)).symm.trans
      (ENat.natCast_toNat Module.length_ne_top).symm
  refine ⟨e,he,fun p => ⟨e,OMA.partial_1 R p ?_ e he,le_rfl⟩⟩
  have hp : p = (⟨maximalIdeal R, inferInstance⟩ : PrimeSpectrum R) := Subsingleton.elim _ _
  rw [hp]
  exact maximalIdeal.isMaximal R
