import OMAStatements.S_mo_130013
import Mathlib
-- ID: mo-130013
-- UTC: 2026-12-22T22:52:33Z
-- SHA: ceab7d99021c125acfadc2cfc7075ca52271bb33
-- Model: GPT-6
-- Each embedded prime is the annihilator of a nonzero square-zero class.
-- The missing step is to bound the number of distinct such annihilators
-- by the product of degrees in the generically reduced case.

theorem OMA.partial_1 {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I p : Ideal R) (hp : p ∈ associatedPrimes R (R ⧸ I) \ I.minimalPrimes) :
    ∃ x : R, x ∉ I ∧ x * x ∈ I ∧ ∀ r : R, r ∈ p ↔ r * x ∈ I := by
  obtain ⟨prime, y, he⟩ := isAssociatedPrime_iff.mp hp.1
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  have ann (r : R) : r ∈ p ↔ r * x ∈ I := by
    rw [he, Submodule.mem_colon_singleton, Submodule.mem_bot]
    change Ideal.Quotient.mk I (r * x) = 0 ↔ _
    exact Ideal.Quotient.eq_zero_iff_mem
  have incl : I ≤ p := fun r hr => (ann r).mpr (I.mul_mem_right x hr)
  refine ⟨x, ?_, (ann x).mp ?_, ann⟩
  · intro hx
    exact prime.ne_top (top_unique fun r _ => (ann r).mpr (I.mul_mem_left r hx))
  · by_contra hx
    apply hp.2
    refine ⟨⟨prime, incl⟩, ?_⟩
    intro q hq hle r hr
    exact (hq.1.mem_or_mem (hq.2 ((ann r).mp hr))).resolve_right (fun h => hx (hle h))

theorem OMA.partial_2 {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) (hI : I.IsRadical) :
    (associatedPrimes R (R ⧸ I) \ I.minimalPrimes).ncard = 0 := by
  suffices associatedPrimes R (R ⧸ I) \ I.minimalPrimes = ∅ by simp [this]
  apply Set.eq_empty_of_forall_notMem
  intro p hp
  obtain ⟨x, hx, hxx, _⟩ := OMA.partial_1 I p hp
  exact hx (hI (show x ∈ I.radical from ⟨2, by rwa [pow_two]⟩))
