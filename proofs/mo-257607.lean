import OMAStatements.S_mo_257607
import Mathlib

-- Problem: mo-257607
-- Upstream: https://mathoverflow.net/questions/257607
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_257607
namespace OMA.Aux_mo_257607
variable {F : Type} [Field F] (a b c : F)

lemma normMul (x y : Oct F) :
    octNorm a b c (octMul a b c x y) = octNorm a b c x * octNorm a b c y := by
  dsimp only [octNorm, quatNorm, quadNorm, octMul, quatMul, quatConj, quatSmul,
    quatAdd, quadAdd, quadSmul, quadNeg, quadConj, quadMul]
  ring

lemma alt (x y : Oct F) :
    octMul a b c (octMul a b c y x) (octConj x) = octSmul (octNorm a b c x) y := by
  dsimp only [octNorm, quatNorm, quadNorm, octMul, quatMul, quatConj, quatSmul,
    quatAdd, quadAdd, quadSmul, quadNeg, quadConj, quadMul, octSmul, octConj, quatNeg]
  simp only [Oct.mk.injEq, Quat.mk.injEq, Quad.mk.injEq]
  exact ⟨⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩, ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩⟩

lemma cancel (u : Oct F) (s : F) (hs : s ≠ 0) (h : octSmul s u = octZero) :
    u = octZero := by
  obtain ⟨⟨⟨_,_⟩,⟨_,_⟩⟩,⟨⟨_,_⟩,⟨_,_⟩⟩⟩ := u
  simpa [octSmul, quatSmul, quadSmul, octZero, hs] using h

lemma definite (v : ℚ × ℚ × Oct ℚ) (hv : cayleyQuad (-1) (-1) (-1) v = 0)
    (hs : v.1 + v.2.1 = 0) : v = (0, 0, octZero) := by
  obtain ⟨r,t,⟨⟨p,q⟩,⟨u,w⟩⟩,⟨⟨d,e⟩,⟨f,g⟩⟩⟩ := v
  change r + t = 0 at hs
  have ht : t = -r := by linarith
  subst t
  dsimp only [cayleyQuad, octNorm, quatNorm, quadNorm] at hv
  have hz : r^2 + p^2 + q^2 + u^2 + w^2 + d^2 + e^2 + f^2 + g^2 = 0 := by
    linarith
  simp [octZero]
  split_ands <;> nlinarith [sq_nonneg r, sq_nonneg p, sq_nonneg q, sq_nonneg u,
    sq_nonneg w, sq_nonneg d, sq_nonneg e, sq_nonneg f, sq_nonneg g]

lemma combination (v w : ℚ × ℚ × Oct ℚ) (s t : ℚ) :
    cayleyQuad (-1) (-1) (-1) (vecAdd (vecSmul s v) (vecSmul t w)) =
      s^2 * cayleyQuad (-1) (-1) (-1) v + t^2 * cayleyQuad (-1) (-1) (-1) w +
      s*t * cayleyPolar (-1) (-1) (-1) v w := by
  dsimp only [cayleyPolar, cayleyQuad, vecAdd, vecSmul, octAdd, octSmul, quatAdd,
    quatSmul, quadAdd, quadSmul, octNorm, quatNorm, quadNorm]
  ring

def diag (r : F) (p : Quat F) : F × F × Oct F := (r, 0, ⟨p,p⟩)

lemma iso (r : F) (p : Quat F) : cayleyQuad a b 1 (diag r p) = 0 := by
  simp [diag, cayleyQuad, octNorm]

lemma orth (r t : F) (p q : Quat F) :
    cayleyPolar a b 1 (diag r p) (diag t q) = 0 := by
  simp [cayleyPolar, diag, cayleyQuad, octNorm, vecAdd, octAdd]

end OMA.Aux_mo_257607

open OMA.Aux_mo_257607

theorem OMA.solution : type_of% @OMA.S_mo_257607.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro F _ a b c r t
    simp [cayleyQuad, octZero, octNorm, quatNorm, quadNorm]
  · intro F _ a b c x y
    exact ⟨normMul a b c x y, alt a b c x y⟩
  · intro F _ a b c u hu hn
    constructor
    · intro x
      rw [normMul, hn, zero_mul]
    · intro z hz
      by_contra h
      apply hu
      apply cancel u _ h
      rw [← alt a b c z u, hz]
      simp [octZero, octMul, quatMul, quatAdd, quatSmul, quadAdd, quadSmul, quadMul, quadConj]
  · intro v w hv hw hp
    by_cases h : w.1 + w.2.1 = 0
    · rw [definite w hw h]
      refine ⟨0, 1, Or.inr one_ne_zero, ?_⟩
      simp [vecSmul, vecAdd, octAdd, octSmul, quatSmul, quatAdd, quadSmul, quadAdd, octZero]
    · refine ⟨w.1 + w.2.1, -(v.1 + v.2.1), Or.inl h, definite _ ?_ ?_⟩
      · rw [combination, hv, hw, hp]
        ring
      · dsimp only [vecAdd, vecSmul]
        ring
  · intro F _ a b
    let r : Fin 5 → F := ![1,0,0,0,0]
    let p : Fin 5 → Quat F := ![⟨⟨0,0⟩,⟨0,0⟩⟩, ⟨⟨1,0⟩,⟨0,0⟩⟩,
      ⟨⟨0,1⟩,⟨0,0⟩⟩, ⟨⟨0,0⟩,⟨1,0⟩⟩, ⟨⟨0,0⟩,⟨0,1⟩⟩]
    refine ⟨fun i => diag (r i) (p i), fun i => iso a b _ _, fun i j => orth a b _ _ _ _, ?_⟩
    intro s hs i
    simp [diag, r, p, vecAdd, vecSmul, octAdd, octSmul, quatSmul, quatAdd,
      quadSmul, quadAdd, octZero] at hs
    fin_cases i <;> simp_all
