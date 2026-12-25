import OMAStatements.S_mo_227551
import Mathlib

-- ID: mo-227551
-- UTC: 2026-12-25T23:48:34Z
-- Source: 0dc1360ce7588103188bc5e2d329242959d1a6e5
-- Model: GPT-6
-- It remains to construct such a family of abelian projections for
-- the Jacobi group algebra and prove density of its translates.
open OMA.S_mo_227551

theorem OMA.partial_1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) {ι : Type*} (p : ι → H →L[ℂ] H)
    (hp : ∀ i, IsAbelianProjection M (p i))
    (hd : Dense (Submodule.span ℂ {v : H | ∃ i, ∃ a ∈ M, ∃ x : H, a (p i x) = v} : Set H)) :
    IsTypeI M := by
  intro z hz hc hs hn
  have c := VonNeumannAlgebra.mem_commutant_iff.mp hc
  obtain ⟨i, hi⟩ : ∃ i, p i * z ≠ 0 := by
    by_contra! h
    apply hn
    have le : Submodule.span ℂ {v : H | ∃ i, ∃ a ∈ M, ∃ x : H, a (p i x) = v} ≤
        z.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, a, ha, x, rfl⟩
      change ((z * a * p i) x) = 0
      rw [← c a ha, mul_assoc, ← c _ (hp i).1, h, mul_zero]
      rfl
    ext x
    exact closure_minimal le z.isClosed_ker (hd x)
  obtain ⟨hm, hq, hab⟩ := hp i
  have zz : z * z = z := hs.isIdempotentElem
  have pp : p i * p i = p i := hq.isIdempotentElem
  refine ⟨p i * z, ⟨mul_mem hm hz, ?_, ?_⟩, hi, by rw [mul_assoc, zz]⟩
  · rw [isStarProjection_iff']
    constructor
    · rw [← mul_assoc, mul_assoc (p i) z, ← c _ hm, ← mul_assoc, pp, mul_assoc, zz]
    · rw [star_mul, hs.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq, c _ hm]
  · intro a ha b hb
    have eq (t : H →L[ℂ] H) :
        p i * z * t * (p i * z) = p i * (z * t * z) * p i := by
      nth_rw 2 [c _ hm]
      simp only [mul_assoc]
    rw [eq a, eq b]
    exact hab _ (mul_mem (mul_mem hz ha) hz) _ (mul_mem (mul_mem hz hb) hz)
