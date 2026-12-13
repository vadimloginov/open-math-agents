import OMAStatements.S_mo_217540
import Mathlib

-- Problem: mo-217540
-- Upstream: https://mathoverflow.net/questions/217540
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_217540

open OMA.S_mo_217540

variable {R : Type} [CommRing R]

lemma step (A : CommAlgCat.{0} R) (p q : PrimeSpectrum R) (hpq : p ≤ q)
    [IsLocalization q.asIdeal.primeCompl A] :
    IsLocalization p.asIdeal.primeCompl (localizeStep A p) := by
  let M := q.asIdeal.primeCompl
  let P := p.asIdeal.map (algebraMap R A)
  have hd : Disjoint (M : Set R) (p.asIdeal : Set R) :=
    Set.disjoint_left.mpr fun _ hx hy => hx ((show p.asIdeal ≤ q.asIdeal from hpq) hy)
  have : P.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint M A _ p.isPrime hd
  have he : P.comap (algebraMap R A) = p.asIdeal :=
    IsLocalization.under_map_of_isPrime_disjoint M A p.isPrime hd
  have hs : stepDenominators A p = P.primeCompl :=
    Submonoid.closure_eq P.primeCompl
  let T := Localization (stepDenominators A p)
  let : Algebra R T := ((algebraMap A T).comp (algebraMap R A)).toAlgebra
  let _ : SMul R T := Algebra.toSMul
  let _ : SMul A T := Algebra.toSMul
  have : IsScalarTower R A T := IsScalarTower.of_algebraMap_eq' rfl
  have : IsLocalization P.primeCompl T := by
    rw [← hs]
    exact Localization.isLocalization
  have ht := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M T P
  change IsLocalization (P.comap (algebraMap R A)).primeCompl T at ht
  simp only [he] at ht
  exact ht

lemma chain (p : PrimeSpectrum R) (qs : List (PrimeSpectrum R))
    (h : (p :: qs).Pairwise (· ≤ ·)) :
    IsLocalization p.asIdeal.primeCompl (iteratedLocalization p qs) := by
  induction qs generalizing p with
  | nil => exact Localization.isLocalization
  | cons q qs ih =>
    obtain ⟨hl, hr⟩ := List.pairwise_cons.mp h
    have := ih q hr
    exact step _ p q (hl q (by simp))

end OMA.Aux_mo_217540

theorem OMA.solution : type_of% @OMA.S_mo_217540.main := by
  intro R _ p qs h
  have := OMA.Aux_mo_217540.chain p qs h
  exact ⟨IsLocalization.algEquiv p.asIdeal.primeCompl _ _⟩
