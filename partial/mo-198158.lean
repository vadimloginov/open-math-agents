import OMAStatements.S_mo_198158
import Mathlib
-- ID: mo-198158
-- UTC: 2026-12-22T20:07:24Z
-- Source: 7339b71074beb90848f97e7d5691fe87ad4313ce
-- Model: GPT-6
-- For a polynomial domain take x to be a variable and the prime to lie
-- over the origin. The class of x survives and has the prescribed annihilator.
-- Still needed: compute the local cohomology and dimension of this example.

theorem OMA.partial_1 {A : Type} [CommRing A] [IsDomain A]
    (x : A) (hx : x ≠ 0) (m : Ideal A)
    (p : Ideal (A ⧸ (Ideal.span {x} * m))) [p.IsPrime]
    (hp : p.comap (Ideal.Quotient.mk _) = m) :
    let q := Ideal.Quotient.mk (Ideal.span {x} * m)
    let f := algebraMap _ (Localization.AtPrime p)
    f (q x) ≠ 0 ∧ ∀ a : A, f (q a) * f (q x) = 0 ↔ a ∈ m := by
  intro q f
  have ann (a : A) : q a * q x = 0 ↔ a ∈ m := by
    rw [← map_mul, mul_comm a x, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton_mul]
    exact ⟨fun ⟨b,hb,e⟩ => mul_left_cancel₀ hx e ▸ hb, fun h => ⟨a,h,rfl⟩⟩
  have nz : f (q x) ≠ 0 := by
    intro h
    obtain ⟨s,hs⟩ := (IsLocalization.map_eq_zero_iff p.primeCompl (Localization.AtPrime p) _).mp h
    obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (s : A ⧸ (Ideal.span {x} * m))
    apply s.property
    rw [← ha] at hs ⊢
    change a ∈ p.comap q
    rw [show p.comap q = m from hp]
    exact (ann a).mp hs
  refine ⟨nz, fun a => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hn
    have hu : IsUnit (f (q a)) := IsLocalization.map_units (Localization.AtPrime p)
      (⟨q a, show a ∉ p.comap q by rwa [show p.comap q = m from hp]⟩ : p.primeCompl)
    exact nz (hu.mul_right_eq_zero.mp h)
  · rw [← map_mul, (ann a).mpr h, map_zero]
