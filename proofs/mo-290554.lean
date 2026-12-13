import OMAStatements.S_mo_290554
import Mathlib

-- Problem: mo-290554
-- Upstream: https://mathoverflow.net/questions/290554
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_290554.main := by
  intro n Ω hb
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  let B := |R| + 1
  refine ⟨2 * B, by unfold B; positivity, ?_⟩
  intro u hu hs
  let E := Fin (n + 1) → ℝ
  let p : E → ℝ := fun x => x 0
  let g : E → ℝ := fun x => u x ^ 2
  let d : E → ℝ := fun x => ‖fderiv ℝ u x‖ ^ 2
  let t : E → ℝ := fun x => p x * (2 * u x * fderiv ℝ u x 1)
  have hz (x : E) (hx : x ∉ Ω) : u x = 0 ∧ fderiv ℝ u x = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport (mt (@hs x) hx),
      fderiv_of_notMem_tsupport ℝ (mt (@hs x) hx)⟩
  have int (f : E → ℝ) (hc : Continuous f) (hf : ∀ x ∉ Ω, f x = 0) : Integrable f :=
    hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        (Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure)
        (fun x hx => subset_closure (by by_contra h; exact hx (hf x h))))
  have cg := hu.continuous
  have cd := hu.continuous_fderiv (by decide)
  have ig : Integrable g := int g (cg.pow 2) (by intro x hx; simp [g, (hz x hx).1])
  have id' : Integrable d := int d (cd.norm.pow 2) (by intro x hx; simp [d, (hz x hx).2])
  have it : Integrable t := int t (by unfold t p; fun_prop)
    (by intro x hx; simp [t, (hz x hx).1])
  have hp (x : E) : fderiv ℝ p x 1 = 1 := by
    rw [show fderiv ℝ p x = _ from (hasFDerivAt_apply (𝕜 := ℝ) 0 x).fderiv]
    rfl
  have du := hu.differentiable (by decide)
  have hg (x : E) : fderiv ℝ g x 1 = 2 * u x * fderiv ℝ u x 1 := by
    unfold g
    rw [((du x).hasFDerivAt.pow 2).fderiv]
    simp [two_smul, two_mul]
  have eq : (∫ x, t x) = - ∫ x, g x := by
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := volume) (f := p) (g := g) (v := 1)
      (by simp_rw [hp, one_mul]; exact ig)
      (by simp_rw [hg]; exact it)
      (int _ ((continuous_apply 0).mul (cg.pow 2)) (by intro x hx; simp [g, (hz x hx).1]))
      (fun x _ => (hasFDerivAt_apply 0 x).differentiableAt)
      (fun x _ => (du x).pow 2)
    simp_rw [hp, one_mul, hg] at h
    exact h
  have hle : (∫ x, -2 * t x) ≤ ∫ x, g x + (2 * B)^2 * d x := by
    apply integral_mono (it.const_mul (-2)) (ig.add (id'.const_mul _))
    intro x
    change -2 * t x ≤ g x + (2 * B)^2 * d x
    by_cases hx : x ∈ Ω
    · have hpx : |p x| ≤ B := by
        change ‖x 0‖ ≤ B
        exact (norm_le_pi_norm x 0).trans ((hR x hx).trans
          ((le_abs_self R).trans (by unfold B; linarith)))
      have hd : |fderiv ℝ u x 1| ≤ ‖fderiv ℝ u x‖ := by
        simpa using (fderiv ℝ u x).le_opNorm (1 : E)
      have hh : (p x * fderiv ℝ u x 1)^2 ≤ (B * ‖fderiv ℝ u x‖)^2 := by
        rw [← sq_abs (p x * _), abs_mul]
        gcongr
      unfold t g d
      nlinarith only [hh, sq_nonneg (u x + 2 * (p x * fderiv ℝ u x 1))]
    · simp [t, g, d, (hz x hx).1, (hz x hx).2]
  rw [integral_const_mul, eq, integral_add ig (id'.const_mul _), integral_const_mul] at hle
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (by intro x hx; simp [(hz x hx).1]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (by intro x hx; simp [(hz x hx).2])]
  change (∫ x, g x) ≤ (2 * B)^2 * ∫ x, d x
  linarith
