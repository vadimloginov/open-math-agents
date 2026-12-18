import OMAStatements.S_mo_375313
import Mathlib

-- Problem: mo-375313
-- Upstream: https://mathoverflow.net/questions/375313
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_375313.main := by
  intro k K _ _ _ _ _ _
  have hfin : FiniteDimensional k K := Module.Finite.of_restrictScalars_finite ℚ k K
  let φ : OMA.S_mo_375313.invariantGenerators k K →* OMA.S_mo_375313.unitH1 k K :=
    (QuotientGroup.mk' _).comp (OMA.S_mo_375313.invariantDelta k K)
  have hsurj : Function.Surjective φ := by
    rintro ⟨q⟩
    obtain ⟨f, hf, hfU⟩ := q
    obtain ⟨x, hx⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units f hf
    have hdx : OMA.S_mo_375313.delta k K x = f := funext fun σ => hx σ
    have hxm : x ∈ OMA.S_mo_375313.invariantGenerators k K := by
      change OMA.S_mo_375313.delta k K x ∈ OMA.S_mo_375313.unitCocycles k K
      rw [hdx]; exact ⟨hf, hfU⟩
    refine ⟨⟨x, hxm⟩, ?_⟩
    change QuotientGroup.mk (OMA.S_mo_375313.invariantDelta k K ⟨x, hxm⟩) = _
    congr 1
    exact Subtype.ext hdx
  have hker : (OMA.S_mo_375313.invariantDelta k K).ker = OMA.S_mo_375313.baseGenerators k K := by
    ext ⟨x, hxm⟩
    rw [MonoidHom.mem_ker]
    change _ ↔ x ∈ (Units.map (algebraMap k K).toMonoidHom).range
    constructor
    · intro h
      have h2 : ∀ σ : K ≃ₐ[k] K, σ (x : K) = x := by
        intro σ
        have := congrArg (fun g : OMA.S_mo_375313.unitCocycles k K =>
          ((g : (K ≃ₐ[k] K) → Kˣ) σ : K)) h
        change (((σ • x) / x : Kˣ) : K) = ((1 : Kˣ) : K) at this
        rw [Units.val_div_eq_div_val, Units.val_one, div_eq_one_iff_eq x.ne_zero] at this
        exact this
      obtain ⟨a, ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (x : K)).2 h2
      have ha0 : a ≠ 0 := by
        rintro rfl; simp at ha; exact x.ne_zero ha.symm
      refine ⟨Units.mk0 a ha0, Units.ext ?_⟩
      simpa using ha
    · rintro ⟨a, rfl⟩
      apply Subtype.ext
      funext σ
      apply Units.ext
      change (((σ • Units.map (algebraMap k K).toMonoidHom a) /
        Units.map (algebraMap k K).toMonoidHom a : Kˣ) : K) = 1
      rw [Units.val_div_eq_div_val]
      simp [AlgEquiv.commutes]
  have hk : φ.ker = OMA.S_mo_375313.integralGenerators k K ⊔
      OMA.S_mo_375313.baseGenerators k K := by
    ext x
    rw [MonoidHom.mem_ker]
    change (QuotientGroup.mk (OMA.S_mo_375313.invariantDelta k K x) :
      OMA.S_mo_375313.unitH1 k K) = 1 ↔ _
    rw [QuotientGroup.eq_one_iff, ← Subgroup.mem_comap, Subgroup.comap_map_eq, hker]
  exact ⟨((QuotientGroup.quotientMulEquivOfEq hk).symm.trans
    (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)).symm⟩
