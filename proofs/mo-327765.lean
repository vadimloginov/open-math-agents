import OMAStatements.S_mo_327765
import Mathlib

-- Problem: mo-327765
-- Upstream: https://mathoverflow.net/questions/327765
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped BigOperators


theorem OMA.solution : type_of% @OMA.S_mo_327765.main := by
  intro n X ρ₀ hρ₀d hρ₀p
  have part1 : ∀ u : (Fin n → ℝ) → ℝ, (∀ x, DifferentiableAt ℝ u x) →
      (OMA.S_mo_327765.IsInvariantDensity (fun x => Real.exp (-u x) * ρ₀ x) X ↔
        ∀ x, fderiv ℝ u x (X x) = OMA.S_mo_327765.volDiv ρ₀ X x) := by
    intro u hu
    have key : ∀ x, fderiv ℝ (fun x => Real.exp (-u x) * ρ₀ x) x (X x) =
        Real.exp (-u x) * fderiv ℝ ρ₀ x (X x) +
          ρ₀ x * (Real.exp (-u x) * -(fderiv ℝ u x (X x))) := by
      intro x
      have h : HasFDerivAt (fun x => Real.exp (-u x) * ρ₀ x)
          (Real.exp (-u x) • fderiv ℝ ρ₀ x + ρ₀ x • (Real.exp (-u x) • -(fderiv ℝ u x))) x :=
        ((hu x).hasFDerivAt.neg.exp).mul (hρ₀d x).hasFDerivAt
      rw [h.fderiv]
      rfl
    have pt : ∀ x, (fderiv ℝ (fun x => Real.exp (-u x) * ρ₀ x) x (X x) +
        Real.exp (-u x) * ρ₀ x * OMA.S_mo_327765.euclidDiv X x = 0 ↔
        fderiv ℝ u x (X x) = OMA.S_mo_327765.volDiv ρ₀ X x) := by
      intro x
      rw [key x]
      unfold OMA.S_mo_327765.volDiv
      have hE : 0 < Real.exp (-u x) := Real.exp_pos _
      have hr : 0 < ρ₀ x := hρ₀p x
      constructor
      · intro h
        have h1 : Real.exp (-u x) * (fderiv ℝ ρ₀ x (X x) - ρ₀ x * fderiv ℝ u x (X x)
            + ρ₀ x * OMA.S_mo_327765.euclidDiv X x) = 0 := by
          rw [← h]; ring
        have h2 : fderiv ℝ ρ₀ x (X x) - ρ₀ x * fderiv ℝ u x (X x)
            + ρ₀ x * OMA.S_mo_327765.euclidDiv X x = 0 := by
          rcases mul_eq_zero.mp h1 with h3 | h3
          · exact absurd h3 (ne_of_gt hE)
          · exact h3
        have h4 : fderiv ℝ ρ₀ x (X x) / ρ₀ x =
            fderiv ℝ u x (X x) - OMA.S_mo_327765.euclidDiv X x := by
          rw [div_eq_iff (ne_of_gt hr)]
          linear_combination h2
        linarith
      · intro h
        have hb' : fderiv ℝ ρ₀ x (X x) =
            (fderiv ℝ u x (X x) - OMA.S_mo_327765.euclidDiv X x) * ρ₀ x := by
          rw [← div_eq_iff (ne_of_gt hr)]
          linarith
        linear_combination Real.exp (-u x) * hb'
    unfold OMA.S_mo_327765.IsInvariantDensity
    exact forall_congr' pt
  refine ⟨part1, ?_⟩
  constructor
  · rintro ⟨ρ, hρd, hρp, hinv⟩
    have hLex : ∃ L : ℝ → ℝ, ∀ a : ℝ, 0 < a → Real.exp (L a) = a ∧ DifferentiableAt ℝ L a := by
      classical
      let L : ℝ → ℝ := fun y => if h : 0 < y then ((Real.expOrderIso.symm ⟨y, h⟩ : ℝ)) else 0
      have hL : ∀ y, 0 < y → Real.exp (L y) = y := by
        intro y hy
        simp only [L, dif_pos hy]
        have := Real.coe_expOrderIso_apply (Real.expOrderIso.symm ⟨y, hy⟩)
        rw [← this, OrderIso.apply_symm_apply]
      have hcont : ContinuousOn L (Set.Ioi 0) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have e : (Set.Ioi (0:ℝ)).domRestrict L = fun y => ((Real.expOrderIso.symm y : ℝ)) := by
          funext y
          exact dif_pos y.2
        rw [e]
        exact Real.expOrderIso.symm.continuous
      refine ⟨L, fun a ha => ⟨hL a ha, ?_⟩⟩
      have hca : ContinuousAt L a := hcont.continuousAt (Ioi_mem_nhds ha)
      have hd : HasDerivAt L (Real.exp (L a))⁻¹ a := by
        apply HasDerivAt.of_local_left_inverse hca (Real.hasDerivAt_exp (L a)) (Real.exp_pos _).ne'
        filter_upwards [Ioi_mem_nhds ha] with y hy
        exact hL y hy
      exact hd.differentiableAt
    obtain ⟨L, hL⟩ := hLex
    have hu : ∀ x, DifferentiableAt ℝ (fun x => L (ρ₀ x) - L (ρ x)) x := by
      intro x
      exact ((hL _ (hρ₀p x)).2.comp x (hρ₀d x)).sub ((hL _ (hρp x)).2.comp x (hρd x))
    refine ⟨fun x => L (ρ₀ x) - L (ρ x), hu, ?_⟩
    have heq : (fun x => Real.exp (-(L (ρ₀ x) - L (ρ x))) * ρ₀ x) = ρ := by
      funext x
      have h0 : ρ₀ x ≠ 0 := ne_of_gt (hρ₀p x)
      rw [neg_sub, Real.exp_sub, (hL _ (hρ₀p x)).1, (hL _ (hρp x)).1]
      field_simp
    apply (part1 _ hu).mp
    convert hinv using 1
  · rintro ⟨u, hud, hu⟩
    exact ⟨fun x => Real.exp (-u x) * ρ₀ x, fun x => ((hud x).neg.exp).mul (hρ₀d x),
      fun x => mul_pos (Real.exp_pos _) (hρ₀p x), (part1 u hud).mpr hu⟩
