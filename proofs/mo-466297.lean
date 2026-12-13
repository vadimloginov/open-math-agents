import OMAStatements.S_mo_466297
import Mathlib

-- Problem: mo-466297
-- Upstream: https://mathoverflow.net/questions/466297
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_466297.main := by
  intro E _ _ _ r a b g _ ha hab hg hc y z hy hz
  let S : Set ℝ :=
        {L : ℝ | ∃ (γ γ' : ℝ → E),
          γ 0 = y ∧ γ 1 = z ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ t‖ < r) ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ (γ' t) t) ∧
          ContinuousOn γ' (Set.Icc 0 1) ∧
          ContinuousOn (fun t => Real.sqrt (g (γ t) (γ' t))) (Set.Icc 0 1) ∧
          L = ∫ t in (0 : ℝ)..1, Real.sqrt (g (γ t) (γ' t))}
  change a * ‖y - z‖ ≤ sInf S ∧ sInf S ≤ b * ‖y - z‖
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hu := Set.uIcc_of_le h01
  rw [norm_sub_rev y z]
  have low : ∀ L ∈ S, a * ‖z - y‖ ≤ L := by
    rintro L ⟨p, v, h0, h1, hp, hd, hv, hl, rfl⟩
    rw [← hu] at hv hl hd
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hv.intervalIntegrable
    rw [h1, h0] at hi
    calc
      _ = a * ‖∫ t in (0 : ℝ)..1, v t‖ := by rw [hi]
      _ ≤ a * ∫ t in (0 : ℝ)..1, ‖v t‖ :=
        mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm h01) ha.le
      _ = ∫ t in (0 : ℝ)..1, a * ‖v t‖ := (intervalIntegral.integral_const_mul _ _).symm
      _ ≤ _ := by
        apply intervalIntegral.integral_mono_on h01
          (continuousOn_const.mul hv.norm).intervalIntegrable hl.intervalIntegrable
        intro t ht
        apply Real.le_sqrt_of_sq_le
        change (a * ‖v t‖) ^ 2 ≤ _
        rw [mul_pow]
        exact (hg _ (hp t ht) _).1
  let p : ℝ → E := fun t => y + t • (z - y)
  have hp : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖p t‖ < r := by
    intro t ht
    have h := convex_ball (0 : E) r
      (show y ∈ Metric.ball (0 : E) r by simpa using hy)
      (show z ∈ Metric.ball (0 : E) r by simpa using hz)
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    rw [show p t = (1 - t) • y + t • z by unfold p; module]
    simpa using h
  let f := fun t => Real.sqrt (g (p t) (z - y))
  have hf : ContinuousOn f (Set.Icc 0 1) :=
    ((hc (z - y)).comp (show Continuous p by unfold p; fun_prop).continuousOn hp).sqrt
  have hm : (∫ t in (0 : ℝ)..1, f t) ∈ S := by
    refine ⟨p, fun _ => z - y, by simp [p], by simp [p], hp, ?_, continuousOn_const, hf, rfl⟩
    intro t _
    simpa [p] using ((hasDerivAt_id' t).smul_const (z - y)).const_add y
  refine ⟨le_csInf ⟨_, hm⟩ low, (csInf_le ⟨_, low⟩ hm).trans ?_⟩
  rw [← hu] at hf
  calc
    _ ≤ ∫ _t in (0 : ℝ)..1, b * ‖z - y‖ := by
      apply intervalIntegral.integral_mono_on h01 hf.intervalIntegrable intervalIntegrable_const
      intro t ht
      refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (ha.le.trans hab) (norm_nonneg _), ?_⟩
      rw [mul_pow]
      exact (hg _ (hp t ht) _).2
    _ = _ := by simp
