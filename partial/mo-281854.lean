import OMAStatements.S_mo_281854
import Mathlib

-- ID: mo-281854
-- UTC: 2026-12-22T22:24:52Z
-- SHA: 788c73118f5e47a20e818f9496931043ff90016c
-- Model: GPT-6

open CategoryTheory OMA.S_mo_281854

-- It remains to handle nonnormal points of local dimension greater than one.
-- At a normal point the local ring is itself a localization of the normalization.
theorem OMA.partial_1 (A : Type) [CommRing A] [IsDomain A]
    (h : Gorenstein (integralClosure A (FractionRing A)))
    (p : PrimeSpectrum A) (hn : IsIntegrallyClosed (Localization.AtPrime p.asIdeal)) :
    LocalGorenstein (Localization.AtPrime p.asIdeal) := by
  let R := Localization.AtPrime p.asIdeal
  let K := FractionRing A
  let B := integralClosure A K
  have inj := IsFractionRing.injective R K
  have ex (b : B) : ∃ r : R, algebraMap R K r = b.val :=
    (isIntegrallyClosed_iff K).mp hn ((show IsIntegral A b.val from b.property).tower_top)
  choose g hg using ex
  let f : B →+* R :=
    { toFun := g
      map_zero' := inj (by rw [hg, map_zero]; rfl)
      map_one' := inj (by rw [hg, map_one]; rfl)
      map_add' := fun a b => inj (by rw [hg, map_add, hg, hg]; rfl)
      map_mul' := fun a b => inj (by rw [hg, map_mul, hg, hg]; rfl) }
  have hf (x : A) : f (algebraMap A B x) = algebraMap A R x := by
    apply inj
    rw [← IsScalarTower.algebraMap_apply A R K]
    exact hg _
  have fi : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    rw [← hg, ← hg]
    exact congrArg (algebraMap R K) he
  let q := PrimeSpectrum.comap f (IsLocalRing.closedPoint R)
  have unit (b : B) : b ∈ q.asIdeal.primeCompl ↔ IsUnit (f b) := by
    change f b ∉ IsLocalRing.maximalIdeal R ↔ _
    exact IsLocalRing.notMem_maximalIdeal
  letI : Algebra B R := f.toAlgebra
  haveI : IsLocalization q.asIdeal.primeCompl R := by
    rw [isLocalization_iff]
    refine ⟨fun y => (unit y).mp y.property, ?_, ?_⟩
    · intro z
      obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj p.asIdeal.primeCompl z
      have u : algebraMap A B s ∈ q.asIdeal.primeCompl := by
        rw [unit, hf]
        exact IsLocalization.map_units R s
      refine ⟨⟨algebraMap A B a, ⟨_, u⟩⟩, ?_⟩
      change z * f (algebraMap A B s) = f (algebraMap A B a)
      rw [hf, hf]
      exact hs
    · intro x y e
      exact ⟨1, by rw [fi e]⟩
  let e := (IsLocalization.algEquiv q.asIdeal.primeCompl
    (Localization.AtPrime q.asIdeal) R).toRingEquiv
  obtain ⟨n, hn'⟩ := h q
  refine ⟨n, ?_⟩
  rw [← ModuleCat.injectiveDimension_eq_of_semiLinearEquiv
    (M := ModuleCat.of (Localization.AtPrime q.asIdeal) (Localization.AtPrime q.asIdeal))
    (N := ModuleCat.of R R) e e.toSemilinearEquiv]
  exact hn'
