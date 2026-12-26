import OMAStatements.S_arxiv_2507_05243
import Mathlib
-- ID: arxiv-2507.05243
-- UTC: 2026-12-26T13:48:31Z
-- SHA: 37121b073d6b2192f5bff0ab4d65d3bf9e8345ee
-- Model: GPT-6
-- This bounds the anti-diagonal constant. Comparison with approximate diagonals remains open.
open OMA.S_arxiv_2507_05243
open scoped ENNReal
universe u

set_option maxHeartbeats 1000000 in
theorem OMA.partial_1 {G : Type u} [Group G] (x y : G) (hne : x * y ≠ y * x) :
    ENNReal.ofReal (10 / 9) ≤ stieltjesNorm (antiDiagonalIndicator (G := G)) := by
  apply le_sInf
  rintro C ⟨hc, K, ⟨herm, invK, pos⟩, cross, bound⟩
  rw [ENNReal.ofReal_le_iff_le_toReal hc.ne]
  have diag (z : G × G) (i : Bool) : (K (z,i) (z,i)).re ≤ C.toReal := by
    have e := invK z (1,i) (1,i)
    simp only [mul_one] at e
    rw [e]
    exact (ENNReal.ofReal_le_iff_le_toReal hc.ne).mp (bound i)
  let p : (G × G) × Bool := (1, false)
  let q : (G × G) × Bool := ((x⁻¹, x), false)
  let r : (G × G) × Bool := (1, true)
  let s : (G × G) × Bool := ((y, y⁻¹), true)
  have pr : K p r = 1 := by simp [p, r, cross, antiDiagonalIndicator]
  have ps : K p s = 1 := by simp [p, s, cross, antiDiagonalIndicator]
  have cross' (z : G × G) : K ((1,1),false) (z,true) = antiDiagonalIndicator z := cross z
  have qr : K q r = 1 := by
    rw [← invK (x,x⁻¹) q r]
    simp [q, r, Prod.mk_mul_mk, cross', antiDiagonalIndicator]
  have qs : K q s = 0 := by
    have h : x⁻¹ * y⁻¹ ≠ y⁻¹ * x⁻¹ := by
      intro e
      apply hne
      simpa using congrArg Inv.inv e.symm
    rw [← invK (x,x⁻¹) q s]
    simp [q, s, Prod.mk_mul_mk, cross', antiDiagonalIndicator, h]
  have a := pos 3 ![p,r,s] ![2,-1,-2]
  have b := pos 3 ![q,r,s] ![2,-2,1]
  norm_num [Fin.sum_univ_succ, herm r p, herm s p, herm r q, herm s q,
    pr, ps, qr, qs, Complex.mul_re] at a b
  have dp : (K p p).re ≤ C.toReal := diag _ _
  have dq : (K q q).re ≤ C.toReal := diag _ _
  have dr : (K r r).re ≤ C.toReal := diag _ _
  have ds : (K s s).re ≤ C.toReal := diag _ _
  linarith only [a,b,dp,dq,dr,ds]
