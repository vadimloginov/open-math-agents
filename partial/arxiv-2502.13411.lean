import OMAStatements.S_arxiv_2502_13411
import Mathlib
-- ID: arxiv-2502.13411
-- UTC: 2026-12-26T09:40:28Z
-- SHA: ac67e4484ec9e5058146e3ed77a4cf481a45ebb6
-- Model: GPT-6
-- It remains to construct a classical solution with an atom exceeding 8π.
open OMA.S_arxiv_2502_13411 MeasureTheory Filter Topology

theorem OMA.partial_1 {R m : ℝ} {u : R2 → ℝ → ℝ} {t : ℕ → ℝ} {f : R2 → ℝ}
    (hu : ∀ x ∈ disk R, ∀ s : ℝ, 0 < s → 0 ≤ u x s)
    (ht : Tendsto t atTop atTop) (hm : 0 < m) (hf : ∀ x ∈ disk R, 0 ≤ f x)
    (hw : WeakStarConcentratesAtOrigin R u t m f) : IsGrowUp R u := by
  intro M T
  by_contra! h
  let g (n : ℕ) (x : R2) := max (1 - (n : ℝ) * ‖x‖) 0
  have hc (n : ℕ) : Continuous (g n) := by unfold g; fun_prop
  have hs : MeasurableSet (disk R) := measurableSet_ball
  have hi : IntegrableOn (fun _ : R2 => |M|) (disk R) volume :=
    (continuous_const.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : R2) R)).mono_set Metric.ball_subset_closedBall
  have hb (n : ℕ) (x : R2) : ‖M * g n x‖ ≤ |M| := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ g n x from le_max_right _ _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (max_le (sub_le_self _ (by positivity)) zero_le_one)
  have hl : Tendsto (fun n => ∫ x in disk R, M * g n x) atTop (𝓝 0) := by
    have ha : ∀ᵐ x : R2 ∂volume, x ≠ 0 := by simp [ae_iff]
    simpa using (tendsto_integral_of_dominated_convergence
      (μ := volume.restrict (disk R)) (F := fun n x => M * g n x) (f := fun _ => (0 : ℝ))
      (fun _ => |M|) (fun n => (continuous_const.mul (hc n)).aestronglyMeasurable)
      hi (fun n => Eventually.of_forall (hb n)) (by
        filter_upwards [ae_restrict_of_ae ha] with x hx
        apply tendsto_const_nhds.congr'
        filter_upwards [tendsto_natCast_atTop_atTop.eventually
          (eventually_ge_atTop (1 / ‖x‖))] with n hn
        have hn' := (div_le_iff₀ (norm_pos_iff.mpr hx)).mp hn
        simp [g, max_eq_right (sub_nonpos.mpr hn')]))
  obtain ⟨n, hn⟩ := (hl.eventually (gt_mem_nhds hm)).exists
  have hi' : IntegrableOn (fun x => M * g n x) (disk R) volume :=
    hi.mono' (continuous_const.mul (hc n)).aestronglyMeasurable (Eventually.of_forall (hb n))
  have he := hw (g n) (hc n).continuousOn
  have hl' := le_of_tendsto he (show ∀ᶠ k in atTop,
      (∫ x in disk R, u x (t k) * g n x) ≤ ∫ x in disk R, M * g n x by
    filter_upwards [ht.eventually (eventually_gt_atTop T),
      ht.eventually (eventually_gt_atTop 0)] with k hk hk'
    refine integral_mono_of_nonneg ?_ hi' ?_
    · filter_upwards [ae_restrict_mem hs] with x hx
      exact mul_nonneg (hu x hx _ hk') (le_max_right _ _)
    · filter_upwards [ae_restrict_mem hs] with x hx
      exact mul_le_mul_of_nonneg_right (h _ hk x hx) (le_max_right _ _))
  have hp := setIntegral_nonneg (μ := volume) (f := fun x => f x * g n x) hs
    (fun x hx => mul_nonneg (hf x hx) (le_max_right _ _))
  rw [show g n 0 = 1 by simp [g], mul_one] at hl'
  exact hn.not_ge ((le_add_of_nonneg_right hp).trans hl')
#print axioms OMA.partial_1
