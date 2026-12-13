import OMAStatements.S_mo_353839
import Mathlib

-- Problem: mo-353839
-- Upstream: https://mathoverflow.net/questions/353839
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_353839.main := by
  intro a b u u' v v' v'' φ φ' hab hp hu hv hv' hφ cu' cv' cv'' cφ' γ w ψ
  have hn : ∀ x ∈ Set.Icc a b, v x ≠ 0 := fun x hx => (hp x hx).ne'
  have cu : ContinuousOn u (Set.Icc a b) := fun x hx =>
    (hu x hx).continuousAt.continuousWithinAt
  have cv : ContinuousOn v (Set.Icc a b) := fun x hx =>
    (hv x hx).continuousAt.continuousWithinAt
  have cφ : ContinuousOn φ (Set.Icc a b) := fun x hx =>
    (hφ x hx).continuousAt.continuousWithinAt
  have hn2 : ∀ x ∈ Set.Icc a b, v x ^ 2 ≠ 0 := fun x hx => pow_ne_zero _ (hn x hx)
  have cw : ContinuousOn (deriv w) (Set.Icc a b) :=
    (((cu'.mul cv).sub (cu.mul cv')).div (cv.pow 2) hn2).congr
      (fun x hx => ((hu x hx).div (hv x hx) (hn x hx)).deriv)
  have cψ : ContinuousOn (deriv ψ) (Set.Icc a b) :=
    (((cφ'.mul cv).sub (cφ.mul cv')).div (cv.pow 2) hn2).congr
      (fun x hx => ((hφ x hx).div (hv x hx) (hn x hx)).deriv)
  have i₁ := ((cu'.mul cφ').add (((cv''.div cv hn).mul cu).mul cφ)).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hab
  have i₂ := (((cv.pow 2).mul cw).mul cψ).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hab
  let F := fun x => v' x * w x * φ x
  have endpt (x : ℝ) (hx : x ∈ Set.Icc a b) :
      1 / 2 * (γ x)⁻¹ * deriv γ x * u x * φ x = F x := by
    have eg : deriv γ x = _ := ((hv x hx).pow 2).deriv
    rw [eg]
    dsimp [γ, F, w]
    have := hn x hx
    field_simp
  rw [endpt b ⟨hab, le_rfl⟩, endpt a ⟨le_rfl, hab⟩, ← sub_eq_iff_eq_add']
  refine (intervalIntegral.integral_sub i₁ i₂).symm.trans ?_
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ (i₁.sub i₂)
  rw [Set.uIcc_of_le hab]
  intro x hx
  have h := hn x hx
  have dw := (hu x hx).div (hv x hx) h
  have dp := (hφ x hx).div (hv x hx) h
  have ew : deriv w x = _ := dw.deriv
  have ep : deriv ψ x = _ := dp.deriv
  simp only [Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
  rw [ew, ep]
  convert ((hv' x hx).mul dw).mul (hφ x hx) using 1
  · rfl
  · rfl
  simp only [Pi.mul_apply, Pi.div_apply]
  field_simp
  ring
