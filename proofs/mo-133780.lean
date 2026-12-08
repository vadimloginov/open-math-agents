import OMAStatements.S_mo_133780
import Mathlib

-- Problem: mo-133780
-- Upstream: https://mathoverflow.net/questions/133780
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux133780

open MeasureTheory ProbabilityTheory

lemma pi_gauss_eq {ι : Type*} [Fintype ι] (v : ι → NNReal) (hv : ∀ j, v j ≠ 0) :
    Measure.pi (fun j => gaussianReal 0 (v j)) =
      (volume : Measure (ι → ℝ)).withDensity
        (fun y => ENNReal.ofReal (∏ j, gaussianPDFReal 0 (v j) (y j))) := by
  classical
  refine Measure.pi_eq fun s hs => ?_
  have hmeas : Measurable (fun y : ι → ℝ => ENNReal.ofReal (∏ j, gaussianPDFReal 0 (v j) (y j))) := by
    refine ENNReal.measurable_ofReal.comp ?_
    exact Finset.measurable_prod _ fun j _ =>
      (measurable_gaussianPDFReal 0 (v j)).comp (measurable_pi_apply j)
  rw [volume_pi, withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hpt : ∀ y : ι → ℝ, (Set.pi Set.univ s).indicator
      (fun y => ENNReal.ofReal (∏ j, gaussianPDFReal 0 (v j) (y j))) y =
      ENNReal.ofReal (∏ j, (s j).indicator (gaussianPDFReal 0 (v j)) (y j)) := by
    intro y
    by_cases hy : y ∈ Set.pi Set.univ s
    · rw [Set.indicator_of_mem hy]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Set.indicator_of_mem (hy j (Set.mem_univ j))]
    · rw [Set.indicator_of_notMem hy]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hy
      obtain ⟨j, hj⟩ := hy
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj _)]
      simp
  simp_rw [hpt]
  have hint : ∀ j, Integrable ((s j).indicator (gaussianPDFReal 0 (v j))) :=
    fun j => (integrable_gaussianPDFReal 0 (v j)).indicator (hs j)
  have hnn : ∀ j x, 0 ≤ (s j).indicator (gaussianPDFReal 0 (v j)) x :=
    fun j x => Set.indicator_nonneg (fun x _ => gaussianPDFReal_nonneg 0 (v j) x) x
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod_dep hint)
    (Filter.Eventually.of_forall fun y => Finset.prod_nonneg fun j _ => hnn j (y j))]
  rw [integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg (fun j _ => integral_nonneg (hnn j))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [gaussianReal_apply_eq_integral 0 (hv j), integral_indicator (hs j)]

lemma map_sum_gauss {ι : Type*} [Fintype ι] (v : ι → NNReal) (a : ι → ℝ) :
    (Measure.pi (fun j => gaussianReal 0 (v j))).map (fun y => ∑ j, a j * y j) =
      gaussianReal 0 (Real.toNNReal (∑ j, a j ^ 2 * (v j : ℝ))) := by
  apply Measure.ext_of_charFun
  funext t
  have hm : ∀ j, AEMeasurable (fun y : ι → ℝ => a j * y j)
      (Measure.pi (fun j => gaussianReal 0 (v j))) :=
    fun j => (measurable_const.mul (measurable_pi_apply j)).aemeasurable
  rw [iIndepFun.charFun_map_fun_sum_eq_prod (X := fun j (y : ι → ℝ) => a j * y j) hm
    (iIndepFun_pi (X := fun j (x : ℝ) => a j * x)
      (fun j => by fun_prop))]
  rw [Finset.prod_apply]
  have h1 : ∀ j, (Measure.pi (fun j => gaussianReal 0 (v j))).map (fun y : ι → ℝ => a j * y j)
      = gaussianReal 0 (.mk (a j ^ 2) (sq_nonneg _) * v j) := by
    intro j
    have := (measurePreserving_eval (fun j => gaussianReal 0 (v j)) j).map_eq
    have h2 : (Measure.pi (fun j => gaussianReal 0 (v j))).map (fun y : ι → ℝ => a j * y j)
        = ((Measure.pi (fun j => gaussianReal 0 (v j))).map (Function.eval j)).map
          (fun x : ℝ => a j * x) := by
      exact (Measure.map_map (by fun_prop) (by fun_prop)).symm
    rw [h2, this, gaussianReal_map_const_mul, mul_zero]
  simp_rw [h1, charFun_gaussianReal]
  rw [← Complex.exp_sum]
  congr 1
  have hnn : 0 ≤ ∑ j, a j ^ 2 * (v j : ℝ) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (v j).coe_nonneg
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_mul, NNReal.coe_mk,
    Real.coe_toNNReal _ hnn]
  push_cast
  rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.sum_mul]

end OMA.Aux133780

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_133780.main := by
  intro n i v hv α t
  set μ := Measure.pi (fun j : {j : Fin n // j ≠ i} => gaussianReal 0 (v j)) with hμ
  have hsplit : ∀ (g : Fin n → ℝ) , ∏ j, g j = g i * ∏ j : {j : Fin n // j ≠ i}, g j := by
    intro g
    rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ i)]
    congr 1
    exact Finset.prod_subtype _ (by simp) _
  have hsplit' : ∀ (g : Fin n → ℝ) , ∑ j, g j = g i + ∑ j : {j : Fin n // j ≠ i}, g j := by
    intro g
    rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ i)]
    congr 1
    exact Finset.sum_subtype _ (by simp) _
  have hS : ∑ j ∈ Finset.univ.erase i, α j ^ 2 * (v j : ℝ)
      = ∑ j : {j : Fin n // j ≠ i}, α j ^ 2 * (v j : ℝ) :=
    Finset.sum_subtype _ (by simp) _
  rw [hS, ← OMA.Aux133780.map_sum_gauss (fun j : {j : Fin n // j ≠ i} => v j) (fun j => α j)]
  have hL : Measurable (fun y : {j : Fin n // j ≠ i} → ℝ => ∑ j : {j : Fin n // j ≠ i}, α j * y j) := by
    fun_prop
  rw [map_measureReal_apply hL measurableSet_Ioi]
  have hset : MeasurableSet ((fun y : {j : Fin n // j ≠ i} → ℝ => ∑ j : {j : Fin n // j ≠ i}, α j * y j) ⁻¹'
      Set.Ioi (-(α i * t))) := hL measurableSet_Ioi
  rw [← integral_indicator_one hset,
    OMA.Aux133780.pi_gauss_eq (fun j : {j : Fin n // j ≠ i} => v j) (fun j => hv j)]
  have hmeas : Measurable (fun y : {j : Fin n // j ≠ i} → ℝ =>
      ENNReal.ofReal (∏ j : {j : Fin n // j ≠ i}, gaussianPDFReal 0 (v j) (y j))) := by
    refine ENNReal.measurable_ofReal.comp ?_
    exact Finset.measurable_prod _ fun j _ =>
      (measurable_gaussianPDFReal 0 (v j)).comp (measurable_pi_apply j)
  rw [integral_withDensity_eq_integral_toReal_smul hmeas
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only
  rw [hsplit, hsplit']
  have hp : 0 ≤ ∏ j : {j : Fin n // j ≠ i}, gaussianPDFReal 0 (v j) (y j) :=
    Finset.prod_nonneg fun j _ => gaussianPDFReal_nonneg _ _ _
  rw [ENNReal.toReal_ofReal hp]
  have e1 : ∀ j : {j : Fin n // j ≠ i},
      (if h : (j : Fin n) = i then t else y ⟨j, h⟩) = y j := fun j => by simp [j.2]
  simp only [e1, dite_true, smul_eq_mul, Set.indicator, Set.mem_preimage, Set.mem_Ioi,
    Pi.one_apply, neg_lt_iff_pos_add']
  ring
