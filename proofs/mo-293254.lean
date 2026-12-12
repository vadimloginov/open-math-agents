import OMAStatements.S_mo_293254
import Mathlib

-- Problem: mo-293254
-- Upstream: https://mathoverflow.net/questions/293254
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Real OMA.S_mo_293254
namespace OMA.Aux_mo_293254

lemma unitSphere (a b c : ℝ) :
    let p := eulerMap a b c
    p.1 ^ 2 + p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2 = 1 := by
  simp only [eulerMap, mul_pow, sin_sq]
  ring

lemma polar (r u v x : ℝ) :
    (u * cos x + r * (-sin x * v))^2 + (u * sin x + r * (cos x * v))^2 =
    u^2 + r^2 * v^2 := by
  linear_combination (u^2 + r^2 * v^2) * sin_sq_add_cos_sq x

lemma speed (b x y z p q : ℝ) :
    (-sin (b/2) * (y/2) * cos p + cos (b/2) * (-sin p * ((x+z)/2)))^2 +
    (-sin (b/2) * (y/2) * sin p + cos (b/2) * (cos p * ((x+z)/2)))^2 +
    (cos (b/2) * (y/2) * cos q + sin (b/2) * (-sin q * ((x-z)/2)))^2 +
    (cos (b/2) * (y/2) * sin q + sin (b/2) * (cos q * ((x-z)/2)))^2 =
    bergerQuad 1 b x y z := by
  rw [add_assoc (_ + _) _ _, polar, polar]
  unfold bergerQuad
  rw [sin_sq b, show cos b = 2 * cos (b/2)^2 - 1 by
    simpa only [show 2 * (b/2) = b by ring] using cos_two_mul (b/2)]
  simp only [mul_pow, neg_sq, sin_sq]
  ring

lemma bounds (a b c d e f g h : ℝ)
    (u : a^2+b^2+c^2+d^2=1) (v : e^2+f^2+g^2+h^2=1) :
    -1 ≤ a*e+b*f+c*g+d*h ∧ a*e+b*f+c*g+d*h ≤ 1 := by
  constructor
  · nlinarith [sq_nonneg (a+e), sq_nonneg (b+f), sq_nonneg (c+g), sq_nonneg (d+h)]
  · nlinarith [sq_nonneg (a-e), sq_nonneg (b-f), sq_nonneg (c-g), sq_nonneg (d-h)]

lemma metric (l x y : ℝ) (hl : 0 < l) (hy : 0 ≤ y) :
    min 1 l ^ 2 * ((1^2 * x^2 + y)/4) ≤ (l^2*x^2+y)/4 ∧
    (l^2*x^2+y)/4 ≤ max 1 l ^ 2 * ((1^2*x^2+y)/4) ∧
    y/4 ≤ (l^2*x^2+y)/4 ∧ (y/4 = (l^2*x^2+y)/4 ↔ x = 0) := by
  have hx := sq_nonneg x
  have hh : 0 ≤ l^2*x^2 := by positivity
  refine ⟨?_, ?_, by linarith, ?_⟩
  · rcases le_total 1 l with h|h
    · rw [min_eq_left h]
      nlinarith [mul_nonneg (show 0 ≤ l^2-1 by nlinarith) hx]
    · rw [min_eq_right h]
      nlinarith [mul_nonneg (show 0 ≤ 1-l^2 by nlinarith) hy]
  · rcases le_total 1 l with h|h
    · rw [max_eq_right h]
      nlinarith [mul_nonneg (show 0 ≤ l^2-1 by nlinarith) hy]
    · rw [max_eq_left h]
      nlinarith [mul_nonneg (show 0 ≤ 1-l^2 by nlinarith) hx]
  · constructor
    · intro he
      have hz : l^2*x^2 = 0 := by linarith
      simpa [hl.ne'] using hz
    · rintro rfl
      ring

lemma energy {l h c L : ℝ} (u : h^2+l^2*c^2=4)
    (v : (h^2+l^4*c^2)*L^2=4*π^2) :
    4*L^2 = 4*π^2 + l^2*(1-l^2)*(c*L)^2 := by
  linear_combination v - L^2 * u

lemma realize (l t x : ℝ) (hl : 1 < l) (hx : (l^2*x)^2 ≤ (2*π)^2)
    (ht : 2*π+(1-l^2)*x=t) :
    ∃ h c L : ℝ, 0 < L ∧ h^2+l^2*c^2=4 ∧
      (h^2+l^4*c^2)*L^2=4*π^2 ∧ 2*π+(1-l^2)*c*L=t := by
  let y := √((2*π)^2-(l^2*x)^2)
  have hy : y^2 = (2*π)^2-(l^2*x)^2 := sq_sqrt (sub_nonneg.mpr hx)
  have hp : 0 < y^2+l^2*x^2 := by
    by_cases hz : x = 0
    · rw [hy, hz]
      ring_nf
      positivity
    · have : 0 < l := by linarith
      positivity
  let L := √(y^2+l^2*x^2)/2
  have hL : 0 < L := by unfold L; positivity
  have hs : 4*L^2 = y^2+l^2*x^2 := by
    unfold L
    rw [div_pow, sq_sqrt hp.le]
    ring
  refine ⟨y/L, x/L, L, hL, ?_, ?_, ?_⟩
  · field_simp
    linarith
  · field_simp
    linear_combination hy
  · field_simp
    exact ht

end OMA.Aux_mo_293254
open OMA.Aux_mo_293254

theorem OMA.solution : type_of% @OMA.S_mo_293254.main := by
  refine ⟨⟨unitSphere, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro a b c t x y z ha hb hc
    have u := hb.div_const 2
    have v := (ha.add hc).div_const 2
    have w := (ha.sub hc).div_const 2
    exact ⟨_, _, _, _, u.cos.mul v.cos, u.cos.mul v.sin, u.sin.mul w.cos,
      u.sin.mul w.sin, speed _ _ _ _ _ _⟩
  · intro a b c d e f
    dsimp only
    obtain ⟨lo, hi⟩ := bounds _ _ _ _ _ _ _ _ (unitSphere a b c) (unitSphere d e f)
    refine ⟨?_, lo, hi, cos_arccos lo hi⟩
    dsimp only [eulerMap]
    rw [show (d-a+(f-c))/2 = (d+f)/2 - (a+c)/2 by ring,
        show (d-a-(f-c))/2 = (d-f)/2 - (a-c)/2 by ring, cos_sub, cos_sub]
    ring
  · intro l b x y z hl
    unfold bergerQuad
    simp only [add_assoc]
    exact metric _ _ _ hl (by positivity)
  · intro l t h c L hl hu _ ht hL u v w
    have e := energy u v
    have hd : 0 < 1-l^2 := by nlinarith
    constructor
    · rw [← w]
      conv => lhs; rw [← Real.sqrt_sq hL.le]
      congr 1
      field_simp
      linear_combination (1-l^2) * e
    · have hp : π ≤ L := by
        nlinarith [show 0 ≤ l^2*(1-l^2)*(c*L)^2 by positivity, pi_pos]
      nlinarith [mul_le_mul_of_nonneg_left ht hl.le, mul_lt_mul_of_pos_right hu pi_pos]
  · intro l t hl ht
    have hd : 0 < l^2-1 := by nlinarith
    have hl2 : 0 < l^2 := by linarith
    rw [div_le_iff₀ hl2]
    constructor
    · rintro ⟨h,c,L,_,_,v,w⟩
      have hb : l^2*(c*L) ≤ 2*π := by
        nlinarith [sq_nonneg (h*L), pi_pos]
      rw [← w]
      linarith only [mul_nonneg hd.le (sub_nonneg.mpr hb)]
    · intro he
      let x := (2*π-t)/(l^2-1)
      have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr ht) hd.le
      apply realize l t x hl
      · apply pow_le_pow_left₀ (by positivity)
        unfold x
        rw [← mul_div_assoc, div_le_iff₀ hd]
        linarith
      · unfold x
        field_simp
        ring
  · intro l t h c L hl ht hL u v w
    have hd : 0 < l^2-1 := by nlinarith
    have hl2 : 0 < l^2 := by linarith
    have e := energy u v
    have gap : (l*t/2)^2-L^2 = (l^2*t-2*π)^2/(4*(l^2-1)) := by
      rw [← w]
      field_simp
      linear_combination -4 * (l^2-1) * e
    refine ⟨?_, gap, ?_, ?_⟩
    · rw [← w]
      conv => lhs; rw [← Real.sqrt_sq hL.le]
      congr 1
      field_simp
      linear_combination (l^2-1) * e
    · have hp : 0 < t := lt_of_lt_of_le (by positivity) ht
      have hp' : 0 < l := by linarith
      have hg : 0 ≤ (l*t/2)^2-L^2 := gap.symm ▸ (by positivity : 0 ≤ (l^2*t-2*π)^2/(4*(l^2-1)))
      nlinarith [show 0 < l*t/2 by positivity]
    · intro hs
      have hp : 0 < t := lt_of_lt_of_le (by positivity) ht
      have hp' : 0 < l := by linarith
      have hn : 0 < l^2*t-2*π := by linarith [(div_lt_iff₀ hl2).mp hs]
      have hg : 0 < (l*t/2)^2-L^2 := by rw [gap]; positivity
      nlinarith [show 0 < l*t/2 by positivity]
