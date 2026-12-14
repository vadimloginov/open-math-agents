import OMAStatements.S_mo_478543
import Mathlib

-- Problem: mo-478543
-- Upstream: https://mathoverflow.net/questions/478543
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory Set Filter OMA.S_mo_478543
open scoped ENNReal Topology

namespace OMA.Aux_mo_478543

lemma supp (x : ℝ) : (Measure.dirac x).support = Icc x x := by
  rw [Icc_self]
  refine Subset.antisymm (Measure.support_subset_of_isClosed isClosed_singleton ?_) ?_
  · simp
  · apply singleton_subset_iff.mpr
    rw [Measure.mem_support_iff_forall]
    intro U hU
    rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]
    exact zero_lt_one

lemma samples (n : ℕ) :
    ∀ᵐ s ∂sampleLaw n (Measure.dirac 0) (Measure.dirac 1), ∀ i, s i = (0, 1) := by
  unfold sampleLaw
  simp only [Measure.dirac_prod_dirac]
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval (fun _ : Fin (n + 1) => Measure.dirac ((0, 1) : ℝ × ℝ)) i).quasiMeasurePreserving.ae (p := fun x => x = (0, 1))
    (by simp)

lemma opt : optimalCost 2 (Measure.dirac 0) (Measure.dirac 1) = 1 := by
  unfold optimalCost
  suffices h : {v | ∃ π : Measure (ℝ × ℝ),
      IsCoupling (Measure.dirac 0) (Measure.dirac 1) π ∧
        v = ∫ p, cost 2 p.1 p.2 ∂π} = {1} by rw [h, csInf_singleton]
  ext v
  constructor
  · rintro ⟨π, ⟨hr, hb⟩, rfl⟩
    have hr' : ∀ᵐ p ∂π, p.1 = 0 :=
      ae_of_ae_map (p := fun x => x = 0) measurable_fst.aemeasurable (by rw [hr]; simp)
    have hb' : ∀ᵐ p ∂π, p.2 = 1 :=
      ae_of_ae_map (p := fun x => x = 1) measurable_snd.aemeasurable (by rw [hb]; simp)
    have hm : π univ = 1 := by
      simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using
        congrArg (fun μ : Measure ℝ => μ univ) hr
    rw [mem_singleton_iff]
    calc
      _ = ∫ _ : ℝ × ℝ, (1 : ℝ) ∂π := by
        apply integral_congr_ae
        filter_upwards [hr', hb'] with p hp hq
        simp [cost, hp, hq]
      _ = 1 := by simp [Measure.real, hm]
  · rintro (rfl : v = 1)
    exact ⟨Measure.dirac (0, 1), ⟨Measure.map_dirac' measurable_fst (0, 1),
      Measure.map_dirac' measurable_snd (0, 1)⟩, by simp [cost]⟩

end OMA.Aux_mo_478543

open OMA.Aux_mo_478543

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478543.main) := by
  intro h
  obtain ⟨L, hL, ht⟩ := h 2 (by norm_num) 0 0 1 1 (Measure.dirac 0) (Measure.dirac 1)
    (supp 0) (supp 1) (by simp) (fun _ _ => 1) (fun _ _ => measurable_const)
    (fun n => (samples n).mono fun s hs i j _ => by simp [hs])
  have hp := abs_pos.mpr hL
  specialize ht (|L| / 2) (by positivity)
  have he := ht.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < 1 from zero_lt_one))
  obtain ⟨n, hn⟩ := he.exists
  change sampleLaw n _ _ _ < 1 at hn
  apply hn.ne
  have : IsProbabilityMeasure (sampleLaw n (Measure.dirac 0) (Measure.dirac 1)) := by unfold sampleLaw; infer_instance
  refine Eq.trans (measure_congr (t := univ) ?_) measure_univ
  filter_upwards [samples n] with s hs
  apply propext
  refine iff_of_true ?_ (mem_univ s)
  change |L| / 2 < abs (abs (meanCost 2 s 1 - optimalCost 2 (Measure.dirac 0) (Measure.dirac 1)) - L)
  have hn' : (n : ℝ) + 1 ≠ 0 := by positivity
  simpa [meanCost, hs, cost, opt, div_self hn'] using half_lt_self hp
