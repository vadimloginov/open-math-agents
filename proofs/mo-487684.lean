import OMAStatements.S_mo_487684
import Mathlib

-- Problem: mo-487684
-- Upstream: https://mathoverflow.net/questions/487684
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_487684.main := by
  intro M E F G _ μ _ _ _ T mass
  constructor
  · intro ω C _ hω hC χ₁ χ₂ hm₁ hb₁ hl₁ hm₂ hb₂ hl₂
    have cutoff (χ : ℕ → M → ℝ) (hm : ∀ n, Measurable (χ n))
        (hb : ∀ n x, 0 ≤ χ n x ∧ χ n x ≤ 1)
        (hl : ∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1)) :
        Tendsto (fun n => T (fun x => χ n x • ω x)) atTop (𝓝 (T ω)) := by
      let g := fun n x => (1 - χ n x) * ‖ω x‖
      have lim : Tendsto (fun n => ∫ x, g n x ∂μ) atTop (𝓝 0) := by
        have h := tendsto_integral_of_dominated_convergence (μ := μ) (F := g)
          (f := fun _ => (0 : ℝ)) (fun _ => C)
          (fun n => (measurable_const.sub (hm n)).aestronglyMeasurable.mul hω)
          (integrable_const C)
          (fun n => ae_of_all μ fun x => by
            obtain ⟨ha, hb'⟩ := hb n x
            simp only [g, Real.norm_eq_abs, abs_of_nonneg
              (mul_nonneg (sub_nonneg.mpr hb') (norm_nonneg (ω x)))]
            exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ha)).trans (hC x))
          (ae_of_all μ fun x => by
            simpa [g] using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hl x)).mul
              (tendsto_const_nhds (x := ‖ω x‖)))
        simpa using h
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) lim
      rw [Real.norm_eq_abs, ← map_sub]
      refine (mass _).trans (le_of_eq ?_)
      apply integral_congr_ae
      exact ae_of_all μ fun x => by
        have he : χ n x • ω x - ω x = (χ n x - 1) • ω x := by rw [sub_smul, one_smul]
        simp only [Pi.sub_apply, g, he, norm_smul,
          Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (hb n x).2), neg_sub]
    have h₁ := cutoff χ₁ hm₁ hb₁ hl₁
    exact ⟨h₁, by simpa using h₁.sub (cutoff χ₂ hm₂ hb₂ hl₂)⟩
  · intro S d p hs hp
    exact ⟨hs, fun η => by rw [hp, map_zero]⟩
