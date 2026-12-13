import OMAStatements.S_mo_191383
import Mathlib

-- Problem: mo-191383
-- Upstream: https://mathoverflow.net/questions/191383
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory Filter OMA.S_mo_191383

theorem OMA.solution : type_of% @OMA.S_mo_191383.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro μ u v _ hd hv hu hi
    let d := fun t => -μ * (2 * u t * v t)
    have hc : ContinuousOn u (Set.Ici 0) :=
      fun t ht => (hd t ht).continuousAt.continuousWithinAt
    have cd : ContinuousOn d (Set.Ioi 0) := by
      apply ContinuousOn.mono _ Set.Ioi_subset_Ici_self
      exact continuousOn_const.mul ((continuousOn_const.mul hc).mul hv)
    have bound (t : ℝ) : |d t| ≤ v t ^ 2 + μ ^ 2 * u t ^ 2 := by
      unfold d
      apply abs_le.mpr
      constructor <;> nlinarith [sq_nonneg (v t + μ * u t), sq_nonneg (v t - μ * u t)]
    have di : IntegrableOn d (Set.Ioi 0) :=
      Integrable.mono' hi (cd.aestronglyMeasurable measurableSet_Ioi)
        (Eventually.of_forall fun t => by simpa only [Real.norm_eq_abs] using bound t)
    have dd : ∀ t ∈ Set.Ici 0, HasDerivAt (fun x => -μ * u x ^ 2) (d t) t := by
      intro t ht
      simpa [d] using ((hd t ht).pow 2).const_mul (-μ)
    have lim : Tendsto (fun x => -μ * u x ^ 2) atTop (nhds 0) := by
      simpa using (hu.pow 2).const_mul (-μ)
    have h := setIntegral_mono_on di hi measurableSet_Ioi
      (fun t _ => (le_abs_self _).trans (bound t))
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' dd di lim] at h
    simpa using h
  · intro μ g hμ
    have hz : poissonMode μ g 0 = g := by simp [poissonMode]
    refine ⟨hz, ?_⟩
    let e := poissonMode μ g
    have he (t : ℝ) : HasDerivAt e (-μ * e t) t := by
      unfold e poissonMode
      rw [show -μ * (g * Real.exp (-μ * t)) =
        g * (Real.exp (-μ * t) * (-μ * 1)) by ring]
      exact ((hasDerivAt_id' t).const_mul (-μ)).exp.const_mul g
    have hl : Tendsto e atTop (nhds 0) := by
      have ht := Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hμ))
      change Tendsto (fun t => g * Real.exp (-μ * t)) atTop (nhds 0)
      simpa [Function.comp_def] using ht.const_mul g
    have lim : Tendsto (fun t => -μ * e t ^ 2) atTop (nhds 0) := by
      simpa using (hl.pow 2).const_mul (-μ)
    have hd : ∀ t ∈ Set.Ici 0, HasDerivAt (fun x => -μ * e x ^ 2)
        (deriv e t ^ 2 + μ ^ 2 * e t ^ 2) t := by
      intro t _
      rw [(he t).deriv]
      rw [show (-μ * e t) ^ 2 + μ ^ 2 * e t ^ 2 =
        -μ * ((2 : ℕ) * e t ^ (2 - 1 : ℕ) * (-μ * e t)) by norm_num; ring]
      exact ((he t).pow 2).const_mul (-μ)
    simpa [e, hz] using integral_Ioi_of_hasDerivAt_of_nonneg' hd
      (fun t _ => by positivity) lim
  · have modes (R : ℝ) (hr : 0 < R) :
        dirichletMode R 0 = 0 ∧ dirichletMode R R = 0 ∧
        (∫ t in (0 : ℝ)..R, dirichletMode R t ^ 2) = R / 2 ∧
        (∫ t in (0 : ℝ)..R, deriv (dirichletMode R) t ^ 2) = Real.pi ^ 2 / (2 * R) := by
      let k := Real.pi / R
      have hk : k ≠ 0 := by unfold k; positivity
      have kr : k * R = Real.pi := div_mul_cancel₀ _ hr.ne'
      have hf : dirichletMode R = fun t => Real.sin (k * t) := by
        funext t
        unfold dirichletMode k
        congr 1
        ring
      rw [hf]
      refine ⟨by simp, by simp [kr], ?_, ?_⟩
      · rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x ^ 2) hk,
          mul_zero, kr, integral_sin_sq]
        simp [k]
        field_simp [Real.pi_ne_zero]
      · have hd (t : ℝ) : deriv (fun x => Real.sin (k * x)) t = Real.cos (k * t) * k := by
          simpa using ((hasDerivAt_id' t).const_mul k).sin.deriv
        simp_rw [hd, mul_pow]
        rw [intervalIntegral.integral_mul_const,
          intervalIntegral.integral_comp_mul_left (fun x => Real.cos x ^ 2) hk,
          mul_zero, kr, integral_cos_sq]
        simp [k]
        field_simp [Real.pi_ne_zero]
    refine ⟨modes, ?_⟩
    intro C hc
    let R := 1 + Real.pi ^ 2 / C
    have hR : 1 < R := by unfold R; exact lt_add_of_pos_right _ (by positivity)
    have hr : 0 < R := by linarith
    refine ⟨R, hr, ?_⟩
    rw [(modes R hr).2.2.2, (modes R hr).2.2.1]
    have eq : C * R = C + Real.pi ^ 2 := by unfold R; field_simp
    field_simp
    nlinarith [mul_pos (show 0 < C * R by positivity) (sub_pos.mpr hR)]
