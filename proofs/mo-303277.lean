import OMAStatements.S_mo_303277
import Mathlib

-- Problem: mo-303277
-- Upstream: https://mathoverflow.net/questions/303277
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open CategoryTheory AlgebraicGeometry
open scoped nonZeroDivisors TensorProduct


namespace OMA.Aux_mo_303277

open OMA.S_mo_303277

theorem finitePresentation {X : Scheme} {R : CommRingCat} (f : X ⟶ Spec R) [IsProper f]
    (h : ∀ y : Spec R, topologicalKrullDim (f.fiber y) ≤ 0) :
    ∃ (A : CommRingCat) (g : R ⟶ A) (e : X ≅ Spec A),
      g.hom.Finite ∧ f = e.hom ≫ Spec.map g := by
  have : LocallyQuasiFinite f :=
    locallyQuasiFinite_iff_isDiscrete_preimage_singleton.mpr fun y => by
      have : LocallyOfFiniteType (f.fiberToSpecResidueField y) := by
        change LocallyOfFiniteType (Limits.pullback.snd f ((Spec R).fromSpecResidueField y))
        infer_instance
      have : IsLocallyNoetherian (f.fiber y) :=
        LocallyOfFiniteType.isLocallyNoetherian (f.fiberToSpecResidueField y)
      have : IsLocallyArtinian (f.fiber y) :=
        IsLocallyArtinian.of_topologicalKrullDim_le_zero (h y)
      exact isDiscrete_iff_discreteTopology.mpr
        ((f.fiberHomeo y).symm.isEmbedding.discreteTopology)
  have : IsFinite f := IsFinite.of_isProper_of_locallyQuasiFinite f
  have : IsAffine X := isAffine_of_isAffineHom f
  let e := X.isoSpec
  obtain ⟨g, hg⟩ := Spec.map_surjective (e.inv ≫ f)
  refine ⟨_, g, e, ?_, ?_⟩
  · apply (IsFinite.SpecMap_iff g).mp
    rw [hg]
    infer_instance
  · simp [hg]

theorem coextendTower (R A : Type) [CommRing R] [CommRing A] [Algebra R A] :
    Nonempty (dualModule ℤ A (ModuleCat.of ℤ ℤ) ≅
      dualModule R A (dualModule ℤ R (ModuleCat.of ℤ ℤ))) := by
  let f := algebraMap ℤ R
  let g := algebraMap R A
  let fg := algebraMap ℤ A
  have hfg : fg = g.comp f := Subsingleton.elim _ _
  let a := ModuleCat.restrictCoextendScalarsAdj fg
  let b := ((ModuleCat.restrictCoextendScalarsAdj g).comp
    (ModuleCat.restrictCoextendScalarsAdj f)).ofNatIsoLeft
      (ModuleCat.restrictScalarsComp' f g fg hfg).symm
  exact ⟨(a.rightAdjointUniq b).app _⟩


section Relative

variable (R A K L : Type) [CommRing R] [CommRing A] [Algebra R A]
  [Field K] [Algebra R K] [Field L] [Algebra A L]
  [Algebra K L] [Algebra R L] [IsScalarTower R K L] [IsScalarTower R A L]

theorem memCodifferent {x : L} :
    x ∈ codifferent R A K L ↔
      ∀ a : A, Algebra.trace K L (x * algebraMap A L a) ∈ (algebraMap R K).range := by
  rw [codifferent, Submodule.mem_traceDual]
  simp [Submodule.mem_one, Algebra.traceForm_apply]

private theorem clearDenominator [IsDomain R] [IsDomain A] [Module.Finite R A] [IsFractionRing A L]
    (x : L) :
    ∃ (a : A) (d : R), d ≠ 0 ∧ d • x = algebraMap A L a := by
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj A⁰ x
  have hb : (b : A) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
  obtain ⟨c, d, hd, hc⟩ := Algebra.IsAlgebraic.exists_smul_eq_mul R a hb
  refine ⟨c, d, hd, ?_⟩
  have hbL : algebraMap A L (b : A) ≠ 0 := by
    rw [← map_zero (algebraMap A L)]
    exact (IsFractionRing.injective A L).ne hb
  apply mul_left_cancel₀ hbL
  change x * algebraMap A L (b : A) = algebraMap A L a at hab
  rw [mul_comm (algebraMap A L (b : A)), smul_mul_assoc, hab,
    ← map_mul (algebraMap A L), ← hc]
  exact ((IsScalarTower.toAlgHom R A L).toLinearMap.map_smul d a).symm

theorem relative [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] [IsDomain A]
    [FaithfulSMul R A] [Module.Finite R A] [IsFractionRing R K] [IsFractionRing A L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    Nonempty (codifferent R A K L ≃ₗ[A] dualModule R A (ModuleCat.of R R)) ∧
      ∃ I : FractionalIdeal A⁰ L, (I : Submodule A L) = codifferent R A K L ∧ I ≠ 0 := by
  classical
  let i : A →ₗ[R] L := (IsScalarTower.toAlgHom R A L).toLinearMap
  let j : R →ₗ[R] K := Algebra.linearMap R K
  have hi : Function.Injective i := IsFractionRing.injective A L
  have hj : Function.Injective j := IsFractionRing.injective R K
  have unitsK (d : R⁰) : IsUnit (algebraMap R (Module.End R K) d) := by
    have hm := (IsLocalization.map_units K d).map (Module.toModuleEnd R K)
    convert hm using 1
    ext z
    exact (IsScalarTower.algebraMap_smul K (d : R) z).symm
  have unitsL (d : R⁰) : IsUnit (algebraMap R (Module.End R L) d) := by
    have hm := (IsLocalization.map_units K d).map (Module.toModuleEnd R L)
    convert hm using 1
    ext z
    exact (IsScalarTower.algebraMap_smul K (d : R) z).symm
  -- Every element of the generic field has a denominator in the base ring.
  have : IsLocalizedModule R⁰ i := by
    refine ⟨unitsL, fun x => ?_, fun h => ⟨1, by simpa using hi h⟩⟩
    obtain ⟨a, d, hd, ha⟩ := clearDenominator R A L x
    exact ⟨⟨a, ⟨d, mem_nonZeroDivisors_iff_ne_zero.mpr hd⟩⟩, ha⟩
  let t (x : L) : L →ₗ[K] K := Algebra.traceForm K L x
  let T (x : codifferent R A K L) : A →ₗ[R] R :=
    (LinearEquiv.ofInjective j hj).symm.toLinearMap.comp
      ((((t x).restrictScalars R).comp i).codRestrict j.range
        (fun a => (memCodifferent R A K L).mp x.2 a))
  have hT (x : codifferent R A K L) (a : A) :
      j (T x a) = t x (i a) :=
    congrArg Subtype.val ((LinearEquiv.ofInjective j hj).apply_symm_apply _)
  let U := (ModuleCat.restrictScalars (algebraMap R A)).obj (ModuleCat.of A A)
  let k : A ≃ₗ[R] U :=
    { toFun := fun a => a
      invFun := fun a => a
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun r a => by
        change r • a = (algebraMap R A r) * a
        exact Algebra.smul_def _ _ }
  let w := ModuleCat.CoextendScalars.equiv (algebraMap R A) (ModuleCat.of R R)
  let F : codifferent R A K L →ₗ[A] dualModule R A (ModuleCat.of R R) :=
    { toFun := fun x => w.symm ((T x).comp k.symm.toLinearMap)
      map_add' := by
        intro x y
        apply ModuleCat.CoextendScalars.ext
        apply LinearMap.ext
        intro a
        change A at a
        apply hj
        change j (T (x + y) a) = j (T x a + T y a)
        rw [j.map_add, hT, hT, hT]
        exact LinearMap.congr_fun ((Algebra.traceForm K L).map_add (x : L) y) (i a)
      map_smul' := by
        intro b x
        apply ModuleCat.CoextendScalars.ext
        apply LinearMap.ext
        intro a
        change A at a
        apply hj
        change j (T (b • x) a) = j (T x (a * b))
        rw [hT, hT]
        change Algebra.trace K L ((b • (x : L)) * algebraMap A L a) =
          Algebra.trace K L ((x : L) * algebraMap A L (a * b))
        rw [Algebra.smul_def, map_mul (algebraMap A L)]
        congr 1
        ring }
  have injF : Function.Injective F := by
    intro x y hxy
    have H : (t x).restrictScalars R = (t y).restrictScalars R := by
      apply IsLocalizedModule.ext (S := R⁰) i unitsK
      ext a
      change t x (i a) = t y (i a)
      rw [← hT, ← hT]
      exact congrArg (fun z : dualModule R A (ModuleCat.of R R) => j (z a)) hxy
    apply Subtype.ext
    apply ((Algebra.traceForm K L).toDual (traceForm_nondegenerate K L)).injective
    ext z
    exact LinearMap.congr_fun H z
  have surjF : Function.Surjective F := by
    intro f
    let fR : A →ₗ[R] R := (w f).comp k.toLinearMap
    let h : L →ₗ[R] K := IsLocalizedModule.lift R⁰ i (j.comp fR) unitsK
    have ha (a : A) : h (i a) = j (f a) := IsLocalizedModule.lift_apply _ _ _ _ _
    let hK : L →ₗ[K] K := h.extendScalarsOfIsLocalization R⁰ K
    let v := (Algebra.traceForm K L).toDual (traceForm_nondegenerate K L)
    let x := v.symm hK
    have hx (a : A) : t x (i a) = j (f a) := by
      change v x (i a) = _
      rw [v.apply_symm_apply]
      exact ha a
    refine ⟨⟨x, (memCodifferent R A K L).mpr fun a => ⟨f a, hx a |>.symm⟩⟩, ?_⟩
    apply ModuleCat.CoextendScalars.ext
    apply LinearMap.ext
    intro a
    change A at a
    apply hj
    exact (hT _ a).trans (hx a)
  let e := LinearEquiv.ofBijective F ⟨injF, surjF⟩
  refine ⟨⟨e⟩, ?_⟩
  have hfinite : Module.Finite R (codifferent R A K L) := by
    have H : Module.Finite R (A →ₗ[R] R) := inferInstance
    let F' : codifferent R A K L →ₗ[R] (A →ₗ[R] R) :=
      { toFun := T
        map_add' := by
          intro x y
          ext a
          apply hj
          rw [LinearMap.add_apply, j.map_add, hT, hT, hT]
          exact LinearMap.congr_fun ((Algebra.traceForm K L).map_add (x : L) y) (i a)
        map_smul' := by
          intro r x
          ext a
          apply hj
          rw [LinearMap.smul_apply, RingHom.id_apply, j.map_smul, hT, hT]
          change Algebra.traceForm K L (r • (x : L)) (i a) =
            r • Algebra.traceForm K L (x : L) (i a)
          simp only [← IsScalarTower.algebraMap_smul K r, map_smul, LinearMap.smul_apply] }
    apply Module.Finite.of_injective F'
    intro x y hxy
    exact injF (congrArg (fun z : A →ₗ[R] R => w.symm (z.comp k.symm.toLinearMap)) hxy)
  have hAfinite : Module.Finite A (codifferent R A K L) := Module.Finite.of_restrictScalars_finite R A _
  let I : FractionalIdeal A⁰ L :=
    ⟨_, FractionalIdeal.isFractional_of_fg (Module.Finite.iff_fg.mp hAfinite)⟩
  refine ⟨I, rfl, fun hzero => ?_⟩
  have hm : (1 : L) ∈ codifferent R A K L := by
    apply (memCodifferent R A K L).mpr
    intro a
    rw [one_mul]
    exact (IsIntegrallyClosed.isIntegral_iff (R := R)).mp
      (Algebra.isIntegral_trace (R := R) (L := K)
        ((Algebra.IsIntegral.isIntegral (R := R) a).algebraMap (B := L)))
  have : (1 : L) ∈ I := hm
  rw [hzero] at this
  exact one_ne_zero ((FractionalIdeal.mem_zero_iff A⁰).mp this)

end Relative


section Extension

variable (R A K L : Type) [CommRing R] [CommRing A] [Algebra R A]
  [Field K] [Algebra R K] [Field L] [Algebra A L]
  [Algebra K L] [Algebra R L] [IsScalarTower R K L] [IsScalarTower R A L]

theorem extendOne : extendBase R A K L (1 : Submodule R K) = 1 := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, ⟨r, rfl⟩, rfl⟩
    exact Submodule.mem_one.mpr ⟨algebraMap R A r, by
      change algebraMap A L (algebraMap R A r) = algebraMap K L (r • (1 : K))
      rw [Algebra.smul_def, mul_one, ← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply]⟩
  · rw [Submodule.one_eq_span]
    apply Submodule.span_le.mpr
    rintro _ rfl
    exact Submodule.subset_span ⟨1, (Submodule.one_le.mp le_rfl), map_one _⟩

theorem extendMul (P Q : Submodule R K) :
    extendBase R A K L (P * Q) = extendBase R A K L P * extendBase R A K L Q := by
  unfold extendBase
  rw [Submodule.span_mul_span]
  refine Submodule.span_eq_span (fun _ h => ?_) (fun _ h => ?_)
  · obtain ⟨x, hx, rfl⟩ := h
    rw [Submodule.mul_eq_span_mul_set] at hx
    refine Submodule.span_induction (fun z hz => ?_) (by simp)
      (fun z w _ _ hz hw => by rw [map_add]; exact Submodule.add_mem _ hz hw)
      (fun r z _ hz => ?_) hx
    · obtain ⟨p, hp, q, hq, rfl⟩ := Set.mem_mul.mp hz
      rw [map_mul]
      exact Submodule.subset_span (Set.mul_mem_mul ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩)
    · rw [Algebra.smul_def, map_mul (algebraMap K L), ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply R A L, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ hz
  · obtain ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, rfl⟩ := Set.mem_mul.mp h
    exact Submodule.subset_span ⟨p * q, Submodule.mul_mem_mul hp hq, map_mul _ _ _⟩

end Extension

section Tower

variable (R A K L : Type) [CommRing R] [CommRing A] [IsDedekindDomain R] [Algebra R A]
  [Field K] [Algebra R K] [Algebra ℚ K] [IsFractionRing R K]
  [Field L] [Algebra A L] [Algebra K L] [Algebra R L] [Algebra ℚ L]
  [IsScalarTower ℤ ℚ K] [IsScalarTower ℤ ℚ L] [IsScalarTower ℚ K L]
  [IsScalarTower R K L] [IsScalarTower R A L] [IsScalarTower ℤ R K] [IsScalarTower ℤ A L]
  [FiniteDimensional ℚ K] [FiniteDimensional K L] [IsIntegralClosure R ℤ K]
  [Module.IsTorsionFree ℤ R]

theorem traceProduct :
    let D := (↑(differentIdeal ℤ R) : FractionalIdeal R⁰ K)
    let J := (↑D⁻¹ : Submodule R K)
    let E := extendBase R A K L J
    let B := extendBase R A K L (D : Submodule R K)
    codifferent ℤ A ℚ L = codifferent R A K L * E ∧
      E * B = 1 ∧ J * (D : Submodule R K) = 1 := by
  classical
  dsimp only
  let D := (↑(differentIdeal ℤ R) : FractionalIdeal R⁰ K)
  let J := (D⁻¹ : FractionalIdeal R⁰ K)
  let E := extendBase R A K L (J : Submodule R K)
  let B := extendBase R A K L (D : Submodule R K)
  have hD : D = (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal R⁰ K))⁻¹ :=
    coeIdeal_differentIdeal ℤ ℚ K R
  have hn : D ≠ 0 := by
    rw [hD]
    exact inv_ne_zero (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)
  have hJ : (J : Submodule R K) = codifferent ℤ R ℚ K := by
    change ((D⁻¹ : FractionalIdeal R⁰ K) : Submodule R K) = _
    rw [hD, inv_inv, FractionalIdeal.coe_dual_one]
    rfl
  have hJD : (J : Submodule R K) * (D : Submodule R K) = 1 := by
    rw [← FractionalIdeal.coe_mul, show J * D = 1 from inv_mul_cancel₀ hn,
      FractionalIdeal.coe_one]
  have hEB : E * B = 1 := by
    dsimp only [E, B]
    rw [← extendMul, hJD, extendOne]
  change codifferent ℤ A ℚ L = codifferent R A K L * E ∧ E * B = 1 ∧ _
  refine ⟨?_, hEB, hJD⟩
  have hmem {x : L} : x ∈ codifferent ℤ A ℚ L ↔
      ∀ a : A, Algebra.trace K L (x * algebraMap A L a) ∈ (J : Submodule R K) := by
    rw [hJ]
    simp only [memCodifferent]
    constructor
    · intro hx a r
      specialize hx (r • a)
      have ht : Algebra.trace K L (x * algebraMap A L (r • a)) =
          Algebra.trace K L (x * algebraMap A L a) * algebraMap R K r := by
        rw [Algebra.smul_def, map_mul (algebraMap A L), ← IsScalarTower.algebraMap_apply,
          IsScalarTower.algebraMap_apply R K L]
        rw [show x * (algebraMap K L (algebraMap R K r) * algebraMap A L a) =
          algebraMap R K r • (x * algebraMap A L a) by rw [Algebra.smul_def]; ring]
        rw [map_smul, smul_eq_mul, mul_comm]
      rwa [← Algebra.trace_trace (R := ℚ) (S := K), ht] at hx
    · intro hx a
      have h := hx a 1
      rwa [map_one, mul_one, Algebra.trace_trace] at h
  -- Testing against the extended different converts the absolute trace condition.
  have hAbsolute : codifferent ℤ A ℚ L = Submodule.traceDual R K B := by
    ext x
    rw [hmem, Submodule.mem_traceDual]
    constructor
    · intro hx z hz
      let g : L →ₗ[R] K := (Algebra.traceForm K L x).restrictScalars R
      have ht : ∀ a : A, ∀ d ∈ (D : Submodule R K),
          g (algebraMap A L a * algebraMap K L d) ∈ (1 : Submodule R K) := by
        intro a d hd
        have h := Submodule.mul_mem_mul (hx a) hd
        rw [hJD] at h
        convert h using 1
        change Algebra.trace K L (x * (algebraMap A L a * algebraMap K L d)) = _
        rw [← mul_assoc, mul_comm _ (algebraMap K L d), ← Algebra.smul_def, map_smul,
          smul_eq_mul, mul_comm]
      apply Submodule.mem_one.mp
      change g z ∈ (1 : Submodule R K)
      have hs : ∀ a : A, g (a • z) ∈ (1 : Submodule R K) := by
        refine Submodule.span_induction (fun y hy a => ?_) (by simp)
          (fun y w _ _ hy hw a => ?_) (fun a y _ hy b => ?_) hz
        · obtain ⟨d, hd, rfl⟩ := hy
          rw [Algebra.smul_def]
          exact ht a d hd
        · rw [smul_add, map_add]
          exact Submodule.add_mem _ (hy a) (hw a)
        · rw [smul_smul]
          exact hy (b * a)
      simpa using hs 1
    · intro hx a
      have hm : Algebra.trace K L (x * algebraMap A L a) ∈ (J : Submodule R K) := by
        have hle : (Submodule.span R {Algebra.trace K L (x * algebraMap A L a)} :
            Submodule R K) * (D : Submodule R K) ≤ 1 := by
          apply Submodule.mul_le.mpr
          intro y hy d hd
          obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
          rw [smul_mul_assoc]
          apply Submodule.smul_mem
          have hd' : algebraMap A L a * algebraMap K L d ∈ B := by
            rw [← Algebra.smul_def]
            exact B.smul_mem a (Submodule.subset_span ⟨d, hd, rfl⟩)
          specialize hx _ hd'
          rw [Algebra.traceForm_apply, ← mul_assoc, mul_comm _ (algebraMap K L d),
            ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm] at hx
          exact Submodule.mem_one.mpr hx
        have h := mul_le_mul' hle (le_refl (J : Submodule R K))
        rw [mul_assoc, mul_comm (D : Submodule R K), hJD, mul_one, one_mul] at h
        exact h (Submodule.mem_span_singleton_self _)
      exact hm
  rw [hAbsolute]
  have hBE : B * E = 1 := by rwa [mul_comm]
  apply le_antisymm
  · have h := Submodule.le_traceDual (A := R) (K := K) (I := Submodule.traceDual R K B)
      (J := B) |>.mp le_rfl
    have hc := mul_le_mul' h (le_refl E)
    rw [mul_assoc, hBE, mul_one] at hc
    exact hc
  · have h : codifferent R A K L * E * B ≤ Submodule.traceDual R K 1 := by
      rw [mul_assoc, hEB, mul_one]
      exact le_rfl
    simpa only [mul_one] using (Submodule.le_traceDual_mul_iff
      (A := R) (K := K) (J := B) (J' := 1)).mpr h

end Tower


section Tensor

variable {R A K L M : Type} [CommRing R] [CommRing A] [Algebra R A]
  [Field K] [Algebra R K] [Field L] [Algebra A L] [Algebra K L] [Algebra R L]
  [IsScalarTower R K L] [IsScalarTower R A L]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]

noncomputable def tensorMap (f : M →ₗ[A] L) (J : Submodule R K) :
    M ⊗[R] J →ₗ[A] L :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun m =>
        { toFun := fun j => f m * algebraMap K L j
          map_add' := by intro x y; simp [mul_add]
          map_smul' := by
            intro r j
            change f m * algebraMap K L (r • (j : K)) = r • (f m * algebraMap K L j)
            rw [Algebra.smul_def, map_mul (algebraMap K L), ← IsScalarTower.algebraMap_apply,
              Algebra.smul_def]
            ring }
      map_add' := by intro x y; ext j; simp [add_mul]
      map_smul' := by
        intro a m
        ext j
        change f (a • m) * algebraMap K L j = a • (f m * algebraMap K L j)
        rw [f.map_smul, smul_mul_assoc] }

theorem tensorMap_tmul (f : M →ₗ[A] L) (J : Submodule R K) (m : M) (j : J) :
    tensorMap f J (m ⊗ₜ[R] j) = f m * algebraMap K L j := rfl

theorem tensorMap_injective (f : M →ₗ[A] L) (hf : Function.Injective f)
    (hi : Function.Injective (algebraMap R K)) (J D : Submodule R K) (hJD : J * D = 1) :
    Function.Injective (tensorMap f J) := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro t ht
  have ht' : tensorMap f J t = 0 := ht
  let i : R →ₗ[R] K := Algebra.linearMap R K
  let N := (LinearMap.ker (LinearMap.toSpanSingleton R (M ⊗[R] J) t)).map i
  -- Each product of a factor and an inverse factor annihilates the kernel element.
  have hN : J * D ≤ N := by
    refine Submodule.mul_le.mpr fun j hj d hd => ?_
    let u : J →ₗ[R] K := (LinearMap.mul R K (d : K)).comp J.subtype
    have hu (z : J) : u z ∈ i.range := by
      have h := Submodule.mul_mem_mul z.2 hd
      rw [hJD] at h
      rw [mul_comm] at h
      exact Submodule.mem_one.mp h
    let q : J →ₗ[R] R :=
      (LinearEquiv.ofInjective i hi).symm.toLinearMap.comp (u.codRestrict i.range hu)
    have hq (z : J) : algebraMap R K (q z) = d * (z : K) :=
      congrArg Subtype.val ((LinearEquiv.ofInjective i hi).apply_symm_apply _)
    let C : M ⊗[R] J →ₗ[R] M := TensorProduct.lift
      { toFun := fun m => q.smulRight m
        map_add' := by intro a b; ext z; simp [smul_add]
        map_smul' := by
          intro r a
          ext z
          change q z • (r • a) = r • (q z • a)
          exact smul_comm _ _ _ }
    have hC (s : M ⊗[R] J) :
        f (C s) = algebraMap K L d * tensorMap f J s := by
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul m z =>
        change f (q z • m) = _
        rw [tensorMap_tmul, f.map_smul_of_tower, Algebra.smul_def,
          IsScalarTower.algebraMap_apply R K L, hq, map_mul]
        ring
      | add s t hs ht => rw [map_add, map_add, map_add, hs, ht, mul_add]
    have hCt : C t = 0 := by
      apply hf
      rw [hC, ht', mul_zero, map_zero]
    let j' : J := ⟨j, hj⟩
    have hscalar (s : M ⊗[R] J) : C s ⊗ₜ[R] j' = q j' • s := by
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul m z =>
        change (q z • m) ⊗ₜ[R] j' = q j' • (m ⊗ₜ[R] z)
        rw [TensorProduct.smul_tmul, ← TensorProduct.tmul_smul]
        congr 1
        apply Subtype.ext
        change q z • (j : K) = q j' • (z : K)
        simp only [Algebra.smul_def, hq]
        ring
      | add s t hs ht => rw [map_add, TensorProduct.add_tmul, hs, ht, smul_add]
    refine ⟨q j', ?_, ?_⟩
    · change q j' • t = 0
      rw [← hscalar, hCt, TensorProduct.zero_tmul]
    · change algebraMap R K (q j') = j * d
      rw [hq, mul_comm]
  rw [hJD] at hN
  obtain ⟨r, hr, hri⟩ := hN ((Submodule.one_le.mp le_rfl) : (1 : K) ∈ (1 : Submodule R K))
  have hr' : r = 1 := hi (hri.trans (map_one _).symm)
  change r • t = 0 at hr
  simpa [hr'] using hr

noncomputable def extendTensor (J D : Submodule R K)
    (hi : Function.Injective (algebraMap R K)) (hA : Function.Injective (algebraMap A L))
    (hJD : J * D = 1) :
    (A ⊗[R] J) ≃ₗ[A] extendBase R A K L J := by
  let f := Algebra.linearMap A L
  let F := tensorMap f J
  have hF : LinearMap.range F = extendBase R A K L J := by
    apply le_antisymm
    · rintro _ ⟨t, rfl⟩
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a j =>
        change algebraMap A L a * algebraMap K L j ∈ extendBase R A K L J
        rw [← Algebra.smul_def]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, j.2, rfl⟩)
      | add s t hs ht => rw [map_add]; exact Submodule.add_mem _ hs ht
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      refine ⟨(1 : A) ⊗ₜ[R] (⟨j, hj⟩ : J), ?_⟩
      simp [F, f, tensorMap_tmul]
  exact (LinearEquiv.ofInjective F (tensorMap_injective f hA hi J D hJD)).trans
    (LinearEquiv.ofEq _ _ hF)

noncomputable def mulTensor (P J D : Submodule A L) (hA : Function.Injective (algebraMap A L))
    (hJD : J * D = 1) : (P ⊗[A] J) ≃ₗ[A] ↥(P * J) := by
  let F := tensorMap (R := A) (K := L) P.subtype J
  have hF : F = Submodule.mulMap P J := by
    apply TensorProduct.ext'
    intro p j
    rw [Submodule.mulMap_tmul]
    change (p : L) * algebraMap L L j = _
    simp
  exact (LinearEquiv.ofInjective F (tensorMap_injective P.subtype Subtype.val_injective hA J D hJD)).trans
    (LinearEquiv.ofEq _ _ (hF ▸ Submodule.mulMap_range P J))

end Tensor


theorem cancelFactor {A L : Type} [CommRing A] [Field L] [Algebra A L]
    (hA : Function.Injective (algebraMap A L)) (P E B : Submodule A L) (hEB : E * B = 1) :
    Nonempty (↥(P * E) ≃ₗ[A] E) ↔ Nonempty (P ≃ₗ[A] A) := by
  have hBE : B * E = 1 := by rwa [mul_comm]
  let e1 : A ≃ₗ[A] (1 : Submodule A L) :=
    (LinearEquiv.ofInjective (Algebra.linearMap A L) hA).trans
      (LinearEquiv.ofEq _ _ (by
        ext x
        exact Submodule.mem_one.symm))
  constructor
  · rintro ⟨e⟩
    let ep : P ≃ₗ[A] ↥((P * E) * B) := LinearEquiv.ofEq _ _ (by rw [mul_assoc, hEB, mul_one])
    let em := mulTensor (P * E) B E hA hBE
    let en := mulTensor E B E hA hBE
    exact ⟨ep.trans (em.symm.trans ((TensorProduct.congr e (LinearEquiv.refl A B)).trans
      (en.trans ((LinearEquiv.ofEq _ _ hEB).trans e1.symm))))⟩
  · rintro ⟨e⟩
    exact ⟨(mulTensor P E B hA hEB).symm.trans
      ((TensorProduct.congr e (LinearEquiv.refl A E)).trans (TensorProduct.lid A E))⟩

end OMA.Aux_mo_303277

open OMA.Aux_mo_303277 OMA.S_mo_303277 in
theorem OMA.solution : type_of% @OMA.S_mo_303277.main := by
  refine ⟨fun f => finitePresentation f, fun R A K L => relative R A K L, coextendTower, ?_⟩
  intro R A K L
  intros
  obtain ⟨heq, hEB, hJD⟩ := traceProduct R A K L
  refine ⟨heq, fun h => ?_⟩
  have : IsFractionRing A L := h
  let D := (↑(differentIdeal ℤ R) : FractionalIdeal R⁰ K)
  let J := (↑D⁻¹ : Submodule R K)
  let E := extendBase R A K L J
  let B := extendBase R A K L (D : Submodule R K)
  let e := extendTensor (A := A) (L := L) J (D : Submodule R K)
    (IsFractionRing.injective R K) (IsFractionRing.injective A L) hJD
  refine ⟨hEB, ⟨e⟩, ?_⟩
  let P := codifferent R A K L
  let ep : codifferent ℤ A ℚ L ≃ₗ[A] ↥(P * E) := LinearEquiv.ofEq _ _ heq
  have H := cancelFactor (IsFractionRing.injective A L) P E B hEB
  exact ⟨fun ⟨g⟩ => H.mp ⟨ep.symm.trans (g.trans e)⟩,
    fun hP => let ⟨g⟩ := H.mpr hP; ⟨ep.trans (g.trans e.symm)⟩⟩
