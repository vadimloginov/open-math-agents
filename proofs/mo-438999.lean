import OMAStatements.S_mo_438999
import Mathlib

-- Problem: mo-438999
-- Upstream: https://mathoverflow.net/questions/438999
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_438999.main := by
  intro m d V R M a b f u α hV hv hR hM ha hu hα hub hroot hf
  let I := Icc (-R) R
  let L := R + M
  have hL : 0 ≤ L := by unfold L; positivity
  let k := (Icc (-L) L).indicator (fun t => |Real.log t|)
  have hk : Integrable k volume := by
    apply (integrable_indicator_iff measurableSet_Icc).2
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le (neg_le_self hL)).1
      intervalIntegral.intervalIntegrable_log').abs
  have kp : ∀ t, 0 ≤ k t := fun t => Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
  let B := |Real.log a| + |b| + d * L
  let C := (∫ _t in I, B) + ∑ _j : Fin d, ∫ t, k t
  have bp : 0 ≤ B := by unfold B; positivity
  have cp : 0 ≤ C := add_nonneg (integral_nonneg fun _ => bp)
    (Finset.sum_nonneg fun _ _ => integral_nonneg kp)
  let g := fun p : (Fin m → ℝ) × ℝ =>
    Real.log ‖u p * ∏ j, ((p.2 : ℂ) - α j p.1)‖
  have gm : Measurable g := by
    unfold g
    apply Measurable.log
    apply Measurable.norm
    apply hu.mul
    apply Finset.measurable_prod
    intro j _
    exact (Complex.continuous_ofReal.measurable.comp measurable_snd).sub
      ((hα j).comp measurable_fst)
  have gs (x) (hx : x ∈ V) :
      Integrable (fun t => g (x,t)) (volume.restrict I) ∧
      (∫ t in I, |g (x,t)|) ≤ C := by
    let w := fun j t => k (t - (α j x).re)
    have wi (j) : Integrable (w j) volume := by
      simpa only [Function.comp_def, sub_eq_add_neg, w] using
        (measurePreserving_add_right volume (-(α j x).re)).integrable_comp_of_integrable hk
    have wr (j) (_ : j ∈ Finset.univ) : Integrable (w j) (volume.restrict I) :=
      (wi j).restrict
    have bi : Integrable (fun _ : ℝ => B) (volume.restrict I) :=
      integrableOn_const (measure_Icc_lt_top.ne)
    have hi := bi.add (integrable_finsetSum Finset.univ wr)
    have hn : ∀ᵐ t ∂volume.restrict I, ∀ j, t ≠ (α j x).re := by
      apply Filter.eventually_all.2
      intro j
      apply ae_restrict_of_ae
      simp [ae_iff]
    have bound : ∀ᵐ t ∂volume.restrict I, ‖g (x,t)‖ ≤ B + ∑ j, w j t := by
      filter_upwards [hn, ae_restrict_mem (show MeasurableSet I from measurableSet_Icc)]
        with t ht htI
      have tr : |t| ≤ R := abs_le.mpr htI
      have low (j) : |t - (α j x).re| ≤ ‖(t : ℂ) - α j x‖ := by
        simpa using Complex.abs_re_le_norm ((t : ℂ) - α j x)
      have pos (j) := abs_pos.mpr (sub_ne_zero.mpr (ht j))
      have up (j) : ‖(t : ℂ) - α j x‖ ≤ L :=
        (norm_sub_le _ _).trans (add_le_add (by simpa using tr) (hroot j x hx))
      have term (j) : |Real.log ‖(t : ℂ) - α j x‖| ≤ L + w j t := by
        have mem := abs_le.mp ((low j).trans (up j))
        unfold w k
        rw [indicator_of_mem (show t - (α j x).re ∈ Icc (-L) L from mem)]
        have lo := Real.log_le_log (pos j) (low j)
        rw [Real.log_abs] at lo
        exact abs_le.mpr ⟨by linarith [neg_le_abs (Real.log (t - (α j x).re))],
          (Real.log_le_self (norm_nonneg _)).trans ((up j).trans
            (le_add_of_nonneg_right (abs_nonneg _)))⟩
      obtain ⟨ua, ub⟩ := hub (x,t) ⟨hx, htI⟩
      have unitB : |Real.log ‖u (x,t)‖| ≤ |Real.log a| + |b| := by
        have lo := Real.log_le_log ha ua
        have hi' := (Real.log_le_self (norm_nonneg _)).trans ub
        exact abs_le.mpr ⟨by linarith [neg_le_abs (Real.log a), abs_nonneg b],
          by linarith [le_abs_self b, abs_nonneg (Real.log a)]⟩
      have nz : ∀ j ∈ Finset.univ, ‖(t : ℂ) - α j x‖ ≠ 0 :=
        fun j _ => ((pos j).trans_le (low j)).ne'
      change ‖Real.log ‖u (x,t) * ∏ j, ((t : ℂ) - α j x)‖‖ ≤ _
      rw [Real.norm_eq_abs, norm_mul, norm_prod, Real.log_mul (ha.trans_le ua).ne'
        (Finset.prod_ne_zero_iff.mpr nz), Real.log_prod nz]
      refine (abs_add_le _ _).trans (le_trans (add_le_add unitB
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => term j)))) ?_)
      simp [Finset.sum_add_distrib, B, add_assoc]
    have gi := hi.mono' (gm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (f := fun t => g (x,t)) bound
    refine ⟨gi, (integral_mono_ae gi.norm hi bound).trans ?_⟩
    change (∫ t in I, B + ∑ j, w j t) ≤ C
    rw [integral_add bi (integrable_finsetSum Finset.univ wr), integral_finsetSum _ wr]
    apply add_le_add le_rfl
    apply Finset.sum_le_sum
    intro j _
    exact (setIntegral_le_integral (wi j) (Filter.Eventually.of_forall fun _ => kp _)).trans_eq
      (integral_sub_right_eq_self k (α j x).re)
  constructor
  · refine ⟨C, cp, ?_⟩
    intro x hx
    have eq : (fun t => Real.log ‖f (x,t)‖) =ᵐ[volume.restrict I] fun t => g (x,t) := by
      filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Icc)] with t ht
      simp only [hf (x,t) ⟨hx, ht⟩, g]
    refine ⟨(gs x hx).1.congr eq.symm, ?_⟩
    exact (integral_congr_ae (eq.mono fun _ h => congrArg abs h)).trans_le (gs x hx).2
  · have ig : IntegrableOn g (V ×ˢ I) volume := by
      unfold IntegrableOn
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      have mg : AEStronglyMeasurable g ((volume.restrict V).prod (volume.restrict I)) :=
        gm.aestronglyMeasurable
      apply (integrable_prod_iff mg).2
      refine ⟨(ae_restrict_mem hV).mono fun x hx => (gs x hx).1, ?_⟩
      have ic : Integrable (fun _ => C) (volume.restrict V) := integrableOn_const hv.ne
      apply ic.mono' mg.norm.integral_prod_right'
      filter_upwards [ae_restrict_mem hV] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact (gs x hx).2
    apply Integrable.congr ig
    filter_upwards [ae_restrict_mem (hV.prod measurableSet_Icc)] with p hp
    simp only [hf p hp, g]
