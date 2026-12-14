import OMAStatements.S_mo_511854
import Mathlib

-- Problem: mo-511854
-- Upstream: https://mathoverflow.net/questions/511854
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_511854

theorem OMA.solution : type_of% @OMA.S_mo_511854.main := by
  constructor
  · intro X E π s z hs hz
    have pb : IsPullback (zeroInclusion s z) (zeroInclusion s z) z s := by
      unfold zeroInclusion
      refine IsPullback.mk' (equalizer.condition s z).symm ?_ ?_
      · intro T a b h _
        exact (cancel_mono (equalizer.ι s z)).mp h
      · intro T a b h
        have hab := congrArg (fun f => f ≫ π) h
        simp only [Category.assoc, hz, hs, Category.comp_id] at hab
        subst b
        exact ⟨equalizer.lift a h.symm, equalizer.lift_ι _ _, equalizer.lift_ι _ _⟩
    refine ⟨pb, fun hz' => ?_⟩
    exact MorphismProperty.of_isPullback (P := @IsProper) pb (inferInstance : IsProper z)
  constructor
  · intro a
    unfold constantSection lineProjection point line
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext x
    simp
  have he : IsEmpty (zeroScheme (constantSection 1) (constantSection 0)) := by
    constructor
    intro x
    have h := congrArg (fun f : zeroScheme (constantSection 1) (constantSection 0) ⟶ line => f x)
      (equalizer.condition (constantSection 1) (constantSection 0))
    let y : PrimeSpectrum ℚ := (zeroInclusion (constantSection 1) (constantSection 0)) x
    change PrimeSpectrum.comap (Polynomial.evalRingHom (1 : ℚ)) y =
      PrimeSpectrum.comap (Polynomial.evalRingHom (0 : ℚ)) y at h
    have hm := congrArg (fun p : PrimeSpectrum (Polynomial ℚ) =>
      Polynomial.X ∈ p.asIdeal) h
    simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, Polynomial.coe_evalRingHom,
      Polynomial.eval_X] at hm
    exact y.isPrime.ne_top (y.asIdeal.eq_top_iff_one.mpr (hm.mpr (zero_mem _)))
  refine ⟨he, ?_⟩
  intro A _ flatPull push
  rintro ⟨β, h⟩
  have hb : β = 0 := by
    ext x
    exact isEmptyElim x
  simp [hb] at h
