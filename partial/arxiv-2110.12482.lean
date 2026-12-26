import OMAStatements.S_arxiv_2110_12482
-- ID: arxiv-2110.12482
-- UTC: 2026-12-26T19:07:25Z
-- SHA: 78d8b55a7c89067272942d122925ba68dd431b92
-- Model: GPT-6

/- Global q = ∞ and a local estimate for every exponent. The volume factor
in the latter must be removed for finite q using transversality. -/

open MeasureTheory OMA.S_arxiv_2110_12482
open scoped ENNReal

theorem OMA.partial_1 {d k : ℕ} (U : Fin k → Set (Point d))
    (hU : ∀ j, IsCompact (U j)) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ g : Fin k → Point d → ℂ,
      (∀ j, MemLp (g j) p (volume.restrict (U j))) →
      ∀ (μ : Measure (Point d × ℝ)) (q : ℝ≥0∞),
      eLpNorm (fun x => ∏ j, extendCap (U j) (g j) x) (q / k) μ ≤
        (C * ∏ j, eLpNorm (g j) p (volume.restrict (U j))) *
          μ Set.univ ^ (q / k).toReal⁻¹ := by
  let c := fun j => volume (U j) ^ (1 - 1 / p.toReal)
  refine ⟨∏ j, c j, ENNReal.prod_lt_top ?_, ?_⟩
  · intro j _
    apply ENNReal.rpow_lt_top_of_nonneg _ (hU j).measure_lt_top.ne
    apply sub_nonneg.mpr
    by_cases h : p = ∞
    · simp [h]
    exact (div_le_self (by norm_num) (by simpa using ENNReal.toReal_mono h hp))
  intro g hg μ q
  apply eLpNorm_le_of_ae_enorm_bound
  apply Filter.Eventually.of_forall
  intro x
  rw [← Finset.prod_mul_distrib, ← ofReal_norm, norm_prod,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
  apply Finset.prod_le_prod'
  intro j _
  rw [ofReal_norm]
  unfold extendCap
  apply (enorm_integral_le_lintegral_enorm _).trans
  simp only [enorm_mul, Complex.enorm_exp_ofReal_mul_I, mul_one]
  rw [← eLpNorm_one_eq_lintegral_enorm, mul_comm]
  simpa [c] using eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp (hg j).aestronglyMeasurable

theorem OMA.partial_2 {d k : ℕ} (U : Fin k → Set (Point d))
    (hU : ∀ j, IsCompact (U j)) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ g : Fin k → Point d → ℂ,
      (∀ j, MemLp (g j) p (volume.restrict (U j))) →
      eLpNorm (fun x => ∏ j, extendCap (U j) (g j) x) (∞ / k) volume ≤
        C * ∏ j, eLpNorm (g j) p (volume.restrict (U j)) := by
  obtain ⟨C,hC,H⟩ := OMA.partial_1 U hU p hp
  refine ⟨C,hC,fun g hg => ?_⟩
  simpa [ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top k)] using H g hg volume ∞

