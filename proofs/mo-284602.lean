import OMAStatements.S_mo_284602
import Mathlib

-- Problem: mo-284602
-- Upstream: https://mathoverflow.net/questions/284602
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux284602
open Filter Function.Periodic Complex
open scoped Topology Real

lemma q_inv {w : ℂ} (hw : w ∈ Metric.ball (0:ℂ) 1) (h0 : w ≠ 0) :
    qParam 1 (invQParam 1 w) = w ∧ 0 < (invQParam 1 w).im := by
  refine ⟨qParam_right_inv one_ne_zero h0, ?_⟩
  rw [im_invQParam]
  have h1 : ‖w‖ < 1 := by simpa using hw
  have h2 : Real.log ‖w‖ < 0 := Real.log_neg (norm_pos_iff.mpr h0) h1
  have h3 : (0:ℝ) < 2 * π := by positivity
  have h4 : -1 / (2 * π) < 0 := div_neg_of_neg_of_pos (by norm_num) h3
  nlinarith

lemma tend (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) :
    Tendsto (F ∘ qParam 1) (comap Complex.im atTop) (𝓝 (F 0)) := by
  have hc : ContinuousAt F 0 :=
    (hF.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp))).continuousAt
  exact hc.tendsto.comp ((qParam_tendsto one_pos).mono_right nhdsWithin_le_nhds)

lemma ev : ∀ᶠ z in comap Complex.im atTop, 0 < z.im :=
  Filter.preimage_mem_comap (Filter.Ioi_mem_atTop 0)

lemma per (z : ℂ) : qParam 1 (z + 1) = qParam 1 z := by
  unfold qParam
  push_cast
  rw [show 2 * (π:ℂ) * I * (z + 1) / 1 = 2 * (π:ℂ) * I * z / 1 + 2 * π * I by ring, exp_add,
    exp_two_pi_mul_I, mul_one]

lemma nebot : (comap Complex.im atTop).NeBot := by
  apply Filter.comap_neBot
  intro t ht
  obtain ⟨a, ha⟩ := Filter.mem_atTop_sets.mp ht
  exact ⟨Complex.I * a, by simpa using ha a le_rfl⟩

end OMA.Aux284602

open OMA.Aux284602 Filter Function.Periodic in
theorem OMA.solution : type_of% @OMA.S_mo_284602.main := by
  refine ⟨fun f => ⟨fun ⟨hp, hd, hb⟩ => ?_, fun ⟨F, hF, hf⟩ => ?_⟩, fun F hF => ⟨tend F hF, ?_, ?_⟩⟩
  · refine ⟨cuspFunction 1 f, ?_, funext fun z => (eq_cuspFunction one_ne_zero hp z).symm⟩
    intro w hw
    apply DifferentiableAt.differentiableWithinAt
    by_cases h0 : w = 0
    · subst h0
      exact differentiableAt_cuspFunction_zero one_pos hp (ev.mono fun z hz => hd z hz) hb
    · obtain ⟨e, hi⟩ := q_inv hw h0
      rw [← e]
      exact differentiableAt_cuspFunction one_ne_zero hp (hd _ hi)
  · subst hf
    refine ⟨fun z => by simp [per], fun z hz => ?_, (tend F hF).isBigO_one ℝ⟩
    have hm : qParam 1 z ∈ Metric.ball (0:ℂ) 1 := by
      simpa using norm_qParam_lt_one one_pos hz
    exact (hF.differentiableAt (Metric.isOpen_ball.mem_nhds hm)).comp z
      (differentiable_qParam z)
  · intro z hz
    have hm : qParam 1 z ∈ Metric.ball (0:ℂ) 1 := by
      simpa using norm_qParam_lt_one one_pos hz
    simpa [smul_eq_mul, mul_assoc] using Complex.hasSum_taylorSeries_on_ball hF hm
  · intro G hG hFG w hw
    by_cases h0 : w = 0
    · subst h0
      have h1 := tend F hF
      have h2 := tend G hG
      have hE : (F ∘ qParam 1) =ᶠ[comap Complex.im atTop] (G ∘ qParam 1) :=
        ev.mono fun z hz => hFG z hz
      have := nebot
      exact tendsto_nhds_unique (h1.congr' hE) h2
    · obtain ⟨e, hi⟩ := q_inv hw h0
      rw [← e]
      exact hFG _ hi
