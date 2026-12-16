import OMAStatements.S_mo_302009
import Mathlib

-- Problem: mo-302009
-- Upstream: https://mathoverflow.net/questions/302009
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_302009
namespace OMA.Aux_mo_302009

def p : Quadratic := ⟨0,0,0,1,0,by simp⟩
def q : Quadratic := ⟨0,0,-1,0,0,by simp⟩

lemma den (z : Plane) : denominator p q z = z.1 * (z.1 ^ 2 + z.2 ^ 2) := by
  simp [denominator, Quadratic.eval, p, q]
  ring

lemma dom (z : Plane) : z ∈ domain p q ↔ z.1 ≠ 0 := by
  change denominator p q z ≠ 0 ↔ _
  rw [den]
  exact ⟨fun h => left_ne_zero_of_mul h, fun h => mul_ne_zero h (by positivity)⟩

lemma rot (z : Plane) (h : z.1 ≠ 0) : leafField p q z = (z.2, -z.1) := by
  have hs : z.1 ^ 2 + z.2 ^ 2 ≠ 0 := by positivity
  unfold leafField
  rw [den]
  ext <;> simp [Quadratic.eval, p, q] <;> field_simp

lemma line (x v : ℝ) :
    HasDerivAt (fun t : ℝ => x + t * v) v 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const v).const_add x

lemma br (z : Plane) (h : z.1 ≠ 0) (w : Plane → ℝ) (d : ℝ)
    (hd : HasDerivAt (fun t : ℝ => w (z + t • (z.2, -z.1))) d 0) :
    bracket (leafField p q) (radialField w) z = d • z := by
  let v := radialField w z
  have he : HasDerivAt (fun t : ℝ => leafField p q (z + t • v)) (v.2, -v.1) 0 := by
    apply ((line z.2 v.2).prodMk (line z.1 v.1).neg).congr_of_eventuallyEq
    filter_upwards [(line z.1 v.1).continuousAt.eventually_ne (show z.1 + 0 * v.1 ≠ 0 by simpa)] with t ht
    exact rot _ ht
  have hl : HasDerivAt (fun t : ℝ => z + t • (z.2, -z.1)) (z.2, -z.1) 0 :=
    (line z.1 z.2).prodMk (line z.2 (-z.1))
  unfold bracket
  rw [rot z h, he.deriv]
  unfold radialField
  erw [(hd.smul hl).deriv]
  ext <;> simp [v, radialField]

end OMA.Aux_mo_302009

open OMA.Aux_mo_302009

theorem OMA.solution : type_of% @OMA.S_mo_302009.main := by
  refine ⟨p, q, ⟨(1,0), (dom _).mpr one_ne_zero⟩, ?_, ?_⟩
  · refine ⟨fun _ => 1, ⟨contDiffOn_const, fun _ _ => one_ne_zero⟩, ?_⟩
    intro z hz
    refine ⟨1, fun t => Real.exp t • z, 0, 1, one_pos, by simp, one_ne_zero, ?_⟩
    intro t _
    have hx : (Real.exp t • z).1 ≠ 0 :=
      mul_ne_zero (Real.exp_pos t).ne' ((dom z).mp hz)
    refine ⟨(dom _).mpr hx, ?_, ?_⟩
    · simpa [radialField] using (Real.hasDerivAt_exp t).smul_const z
    · unfold connection
      rw [br _ hx _ 0 (hasDerivAt_const _ _)]
      simp [determinant]
  · refine ⟨fun z => Real.exp z.2, ⟨by fun_prop, fun _ _ => (Real.exp_pos _).ne'⟩, ?_⟩
    intro z hz hi
    have hx := (dom z).mp hz
    obtain ⟨ε, γ, a, b, hε, hγ, hb, hh⟩ := hi
    have hc := (hh 0 ⟨neg_lt_zero.mpr hε, hε⟩).2.2
    rw [hγ] at hc
    unfold connection at hc
    have hd : HasDerivAt (fun t : ℝ => Real.exp (z.2 + t * -z.1))
        (Real.exp z.2 * -z.1) 0 := by
      simpa using (line z.2 (-z.1)).exp
    rw [br _ hx _ _ hd, rot _ hx] at hc
    have det (c : ℝ) : determinant (z.2, -z.1) (c • z) = c * (z.1 ^ 2 + z.2 ^ 2) := by
      simp [determinant]
      ring
    have zero (c d : ℝ) : determinant (c • z) (d • z) = 0 := by
      simp [determinant]
      ring
    unfold radialField at hc
    rw [zero, det, det, mul_zero, zero_add] at hc
    have hs : z.1 ^ 2 + z.2 ^ 2 ≠ 0 := by positivity
    have he := (Real.exp_pos z.2).ne'
    exact div_ne_zero (mul_ne_zero hb (mul_ne_zero (mul_ne_zero he (neg_ne_zero.mpr hx)) hs))
      (mul_ne_zero he hs) hc
