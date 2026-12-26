import OMAStatements.S_mo_511475
import Mathlib
-- ID: mo-511475
-- UTC: 2026-12-26T10:24:33Z
-- SHA: d7e06dabf84670dd0e9400b13d0ce53fbc1339ec
-- Model: GPT-6
-- Every anisotropic quaternion norm represents every nonzero scalar.
-- The general case of division algebras of higher 2-power degree remains.
open OMA.S_mo_511475

set_option maxHeartbeats 1500000 in
theorem OMA.partial_1 {F : Type*} [Field F] (h : I3Vanishes F) (a b c : Fˣ)
    (q : F → F → F → F → F)
    (hq : ∀ x y z t, q x y z t = x*x - a.val*y*y - b.val*z*z + a.val*b.val*t*t)
    (ha : ∀ x y z t, q x y z t = 0 → x = 0 ∧ y = 0 ∧ z = 0 ∧ t = 0) :
    ∃ x y z t, q x y z t = c.val := by
  obtain ⟨e⟩ := h a b c
  let w : Fin 8 → F := ![1,1,0,0,0,0,0,0]
  let v := e.symm w
  have hn : v ≠ 0 := by
    intro hv
    have hw : w = 0 := by
      apply e.symm.injective
      rw [map_zero]
      exact hv
    have := congrFun hw 0
    simp [w] at this
  have he : q (v 0) (v 1) (v 2) (v 3) = c.val * q (v 4) (v 5) (v 6) (v 7) := by
    have ht := e.symm.map_app w
    change QuadraticMap.weightedSumSquares F (pfisterCoefficients a.val b.val c.val) v = _ at ht
    simp [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_succ, pfisterCoefficients, w] at ht
    rw [hq, hq]
    linear_combination ht
  let D := q (v 4) (v 5) (v 6) (v 7)
  have hd : D ≠ 0 := by
    intro hz
    change _ = _ * D at he
    rw [hz, mul_zero] at he
    obtain ⟨h0,h1,h2,h3⟩ := ha _ _ _ _ he
    obtain ⟨h4,h5,h6,h7⟩ := ha _ _ _ _ hz
    apply hn
    funext i
    fin_cases i <;> assumption
  suffices hh : ∀ X Y Z T R S U L : F, q R S U L ≠ 0 →
      q X Y Z T = c.val * q R S U L → ∃ i j k m, q i j k m = c.val by
    exact hh _ _ _ _ _ _ _ _ (by assumption) he
  intro X Y Z T R S U L hD H
  let d := q R S U L
  refine ⟨(X*R+a.val*Y*S+b.val*Z*U-a.val*b.val*T*L)/d,
    (X*S+Y*R-b.val*Z*L+b.val*T*U)/d,
    (X*U+Z*R+a.val*Y*L-a.val*T*S)/d,
    (X*L+T*R+Y*U-Z*S)/d, ?_⟩
  rw [hq]
  dsimp [d]
  field_simp
  rw [hq, hq] at H
  simp only [hq]
  linear_combination (R*R-a.val*S*S-b.val*U*U+a.val*b.val*L*L) * H
