import OMAStatements.S_mo_478668
import Mathlib

-- Problem: mo-478668
-- Upstream: https://mathoverflow.net/questions/478668
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_478668

theorem OMA.solution : type_of% @OMA.S_mo_478668.main := by
  intro k f x y hy hf hff g
  let a := k / 2
  let w := fun p v : ℝ => ((v ^ p : ℝ) : ℂ)
  have dw (p v : ℝ) (hv : 0 < v) :
      HasDerivAt (w p) ((p : ℂ) * w (p - 1) v) v := by
    simpa only [w, Complex.ofReal_mul] using
      (Real.hasDerivAt_rpow_const (p := p) (Or.inl hv.ne')).ofReal_comp
  have hx (u : ℝ) : partialX g u y = w a y * partialX f u y :=
    deriv_const_mul_field _
  have hxx : partialX (partialX g) x y = w a y * partialX (partialX f) x y := by
    change deriv (fun u => partialX g u y) x = _
    simp only [hx, deriv_const_mul_field]
    rfl
  have dy : (fun v => partialY g x v) =ᶠ[nhds y]
      fun v => (a : ℂ) * w (a - 1) v * f x v + w a v * partialY f x v := by
    filter_upwards [hf, lt_mem_nhds hy] with v hv hpos
    exact ((dw a v hpos).mul hv.hasDerivAt).deriv
  have df : HasDerivAt (f x) (partialY f x y) y := hf.self_of_nhds.hasDerivAt
  have ddf : HasDerivAt (partialY f x) (partialY (partialY f) x y) y := hff.hasDerivAt
  have d2 := ((((dw (a - 1) y hy).const_mul (a : ℂ)).mul df).add
    ((dw a y hy).mul ddf)).congr_of_eventuallyEq dy
  suffices he : maassLaplacian k g x y =
      w a y * (hypLaplacian k f x y + ((a * (1 - a) : ℝ) : ℂ) * f x y) by
    refine ⟨he, fun hcr hh => ?_⟩
    have hz : hypLaplacian k f x y = 0 := by
      simp [hypLaplacian, hcr, hh]
    refine ⟨hz, ?_⟩
    rw [he, hz, zero_add]
    change _ = ((a * (1 - a) : ℝ) : ℂ) * (w a y * f x y)
    ring
  have hyy : partialY (partialY g) x y = _ := d2.deriv
  unfold maassLaplacian hypLaplacian
  rw [hxx, hx, hyy]
  have hw (p : ℝ) : w (p - 1) y = w p y / y := by
    simp only [w, Real.rpow_sub_one hy.ne', Complex.ofReal_div]
  simp only [hw, a]
  push_cast
  have yn : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  field_simp
  ring_nf
  simp [Complex.I_sq]
