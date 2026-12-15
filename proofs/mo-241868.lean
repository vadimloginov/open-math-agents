import OMAStatements.S_mo_241868
import Mathlib

-- Problem: mo-241868
-- Upstream: https://mathoverflow.net/questions/241868
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_241868

open MeasureTheory Set OMA.S_mo_241868
open scoped ENNReal NNReal

lemma total (c : ℝ≥0) (μ : ℝ → ℝ≥0∞)
    (h : ∀ t : ℝ, 0 < t → μ t = ENNReal.ofReal ((c : ℝ) / t)) :
    singularIntegral μ = if c = 0 then 0 else ⊤ := by
  unfold singularIntegral
  rw [lintegral_congr_ae (show μ =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t => ENNReal.ofReal ((c : ℝ) / t) from
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht => h t ht)]
  split
  · subst c
    simp
  next hc =>
    have hp : (0 : ℝ) < c := by exact_mod_cast (pos_of_ne_zero hc)
    by_contra hn
    have hi := (lintegral_ofReal_ne_top_iff_integrable
      (f := fun t : ℝ => (c : ℝ) / t) (by fun_prop)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
        div_nonneg hp.le (le_of_lt ht))).mp hn
    apply not_integrableOn_Ioi_inv (a := 0)
    simpa only [IntegrableOn, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
      using hi.const_mul (c : ℝ)⁻¹

end OMA.Aux_mo_241868

open MeasureTheory Set OMA.S_mo_241868 OMA.Aux_mo_241868
open scoped ENNReal NNReal

theorem OMA.solution : type_of% @OMA.S_mo_241868.main := by
  constructor
  · intro c μ T h hT
    subst T
    refine ⟨total c μ h, ?_⟩
    rw [total c μ h]
    by_cases hc : c = 0 <;> simp [hc]
  intro c hc
  have hp : (0 : ℝ) < c := by exact_mod_cast hc
  have tail : ∀ s : ℝ, 0 < s → scalarTail (scalarDensity c) s =
      ENNReal.ofReal ((c : ℝ) / s) := by
    intro s hs
    have he : {x : ℝ | 0 < x ∧ s < scalarDensity c x} = Ioo 0 ((c : ℝ) / s) := by
      ext x
      simp only [mem_ofPred_eq, mem_Ioo, scalarDensity]
      exact and_congr_right fun hx => by rw [lt_div_iff₀ hx, lt_div_iff₀ hs, mul_comm]
    unfold scalarTail
    rw [he, Real.volume_Ioo, sub_zero]
  have sing : ∀ t : ℝ, 0 < t → scalarSingular (scalarDensity c) t =
      ENNReal.ofReal ((c : ℝ) / t) := by
    intro t ht
    unfold scalarSingular
    apply le_antisymm
    · apply sInf_le
      refine ⟨_, (div_pos hp ht).le, rfl, ?_⟩
      rw [tail _ (div_pos hp ht), div_div_cancel₀ hp.ne']
    · apply le_sInf
      rintro b ⟨s, hs, rfl, hb⟩
      rcases hs.eq_or_lt with rfl | hs'
      · have he : {x : ℝ | 0 < x ∧ 0 < scalarDensity c x} = Ioi 0 := by
          ext x
          exact ⟨fun h => h.1, fun h => ⟨h, div_pos hp h⟩⟩
        unfold scalarTail at hb
        rw [he, Real.volume_Ioi] at hb
        exact False.elim (ENNReal.ofReal_ne_top (r := t) (top_le_iff.mp hb))
      rw [tail s hs', ENNReal.ofReal_le_ofReal_iff ht.le, div_le_iff₀ hs'] at hb
      rw [ENNReal.ofReal_le_ofReal_iff hs, div_le_iff₀ ht, mul_comm]
      exact hb
  have tr : scalarCoreTrace (scalarDensity c) = ⊤ := by
    exact (total c (fun t => ENNReal.ofReal ((c : ℝ) / t)) (fun _ _ => rfl)).trans
      (if_neg hc.ne')
  refine ⟨?_, tail, sing, ?_, tr, ?_⟩
  · intro r _
    filter_upwards with x
    simp only [scalarDensity, div_eq_mul_inv, mul_inv_rev]
    ring
  · rw [tr, total c _ sing, if_neg hc.ne']
  · intro s hs h
    have hz := ae_iff.mp ((ae_restrict_iff' measurableSet_Ioi).mp (h 2 (by norm_num)))
    have hn : volume {x : ℝ | 0 < x ∧ s < scalarDensity c x} = 0 := by
      apply measure_mono_null _ hz
      intro x hx
      change ¬ (x ∈ Ioi (0 : ℝ) → _)
      intro he
      have hh := he hx.1
      unfold scalarProjection at hh
      rw [if_pos hx.2] at hh
      split at hh <;> norm_num at hh
    exact (ENNReal.ofReal_pos.mpr (div_pos hp hs)).ne' ((tail s hs).symm.trans hn)
