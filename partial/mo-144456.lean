import OMAStatements.S_mo_144456
import Mathlib
-- ID: mo-144456
-- UTC: 2026-12-26T16:17:40Z
-- SHA: 04b8a8f2f46b8900ff4b1faf4c77a925700d0e85
-- Model: GPT-6
-- Remaining: construct the trace, prove factoriality and diffuseness,
-- and identify the convolution algebra with a full corner.
open OMA.S_mo_144456

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem OMA.partial_1 (M : VonNeumannAlgebra H) (ht : HasFaithfulNormalTracialState M)
    (p : H →L[ℂ] H) (hp : p ∈ M) (he : IsStarProjection p) :
    IsFiniteProjection M p := by
  obtain ⟨τ, _, _, faithful, cyclic, _⟩ := ht
  refine ⟨hp, he, ?_⟩
  intro v hv h k
  let a : M.toStarSubalgebra := ⟨v, hv⟩
  let b := star a * a
  let c := a * star a
  have hb : b * b = b := by
    apply Subtype.ext
    change star v * v * (star v * v) = star v * v
    rw [h]
    exact he.isIdempotentElem
  have hc : c * b = c := by
    apply Subtype.ext
    change v * star v * (star v * v) = v * star v
    rwa [h]
  have eq : τ (c * c) = τ b := by
    change τ (a * star a * (a * star a)) = τ b
    rw [← mul_assoc, cyclic _ (star a), ← mul_assoc, ← mul_assoc]
    exact congrArg τ (by simpa only [b, mul_assoc] using hb)
  have hz : c - b = 0 := by
    apply faithful
    have sb : star b = b := by simp [b]
    have sc : star c = c := by simp [c]
    rw [star_sub, sc, sb, sub_mul, mul_sub, mul_sub, hb, hc, map_sub, map_sub,
      map_sub, eq, cyclic b c, hc]
    simp [c, b, cyclic a (star a)]
  have heq : v * star v = star v * v :=
    congrArg (fun x : M.toStarSubalgebra => (x : H →L[ℂ] H)) (sub_eq_zero.mp hz)
  exact heq.trans h

theorem OMA.partial_2 (N : VonNeumannAlgebra H) (q : H →L[ℂ] H)
    (hd : Submodule.topologicalClosure
      (Submodule.span ℂ {v : H | ∃ T ∈ N, ∃ w : H, v = T (q w)}) = ⊤)
    (z : H →L[ℂ] H) (hz : ∀ y ∈ N, z * y = y * z) (hq : z * q = 0) : z = 0 := by
  have hk : Submodule.span ℂ {v : H | ∃ T ∈ N, ∃ w : H, v = T (q w)} ≤
      LinearMap.ker z.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨T, hT, w, rfl⟩
    change (z * T * q) w = 0
    rw [hz T hT, mul_assoc, hq, mul_zero]
    rfl
  ext x
  have hx : x ∈ (Submodule.span ℂ {v : H | ∃ T ∈ N, ∃ w : H, v = T (q w)}).topologicalClosure :=
    by rw [hd]; exact Submodule.mem_top
  exact closure_minimal hk z.isClosed_ker hx
