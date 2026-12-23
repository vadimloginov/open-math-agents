import OMAStatements.S_mo_346838
import Mathlib
-- ID: mo-346838
-- UTC: 2026-12-23T12:36:28Z
-- SHA: 8b2ae656f4eddc368afb3edc7b5febf9dc92da70
-- Model: unknown
-- Remaining step: prove interior C² regularity up to a.e. equality from IsWeakSol.

open OMA.S_mo_346838 MeasureTheory
set_option maxHeartbeats 1200000

theorem OMA.partial_1 {n : ℕ} (f : RN n → ℝ)
    (hf : ContDiffOn ℝ 1 f (unitBall n)) (i : Fin n) :
    HasWeakPartialBall f (fun x => fderiv ℝ f x (Pi.single i 1)) i := by
  intro φ ht
  obtain ⟨hd,hc,hs⟩ := ht
  have ho : IsOpen (unitBall n) := by
    unfold unitBall eucNormSq
    exact isOpen_lt (by fun_prop) continuous_const
  let v : RN n := Pi.single i 1
  have aux (a b : RN n → ℝ) (ha : ContinuousOn a (unitBall n)) (hb : Continuous b)
      (hz : ∀ x ∉ tsupport φ, b x = 0) :
      Integrable (fun x => a x * b x) volume ∧
      (∫ x in unitBall n, a x * b x) = ∫ x, a x * b x := by
    constructor
    · apply (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) ?_).mp
      · exact ((ha.mono hs).mul hb.continuousOn).integrableOn_compact hc
      · intro x hx
        by_contra h
        exact hx (by simp [hz x h])
    · apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      simp [hz x (mt (@hs x) hx)]
  have hz : ∀ x ∉ tsupport φ, φ x = 0 := fun x hx =>
    notMem_tsupport_iff_eventuallyEq.mp hx |>.eq_of_nhds
  have h1 := aux (fun x => fderiv ℝ f x v) φ
    ((hf.continuousOn_fderiv_of_isOpen ho le_rfl).clm_apply continuousOn_const)
    hd.continuous hz
  have h2 := aux f (fun x => fderiv ℝ φ x v) hf.continuousOn
    ((hd.continuous_fderiv (by simp)).clm_apply continuous_const)
    (fun x hx => by simp [fderiv_of_notMem_tsupport ℝ hx])
  have h3 := aux f φ hf.continuousOn hd.continuous hz
  have eq := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := f) (g := φ) (v := v) h1.1 h2.1 h3.1
    (fun x hx => (hf.differentiableOn one_ne_zero).differentiableAt (ho.mem_nhds (hs hx)))
    (fun x _ => hd.differentiable (by simp) x)
  exact h1.2.trans (by rw [show Pi.single i (1 : ℝ) = v from rfl, h2.2, eq, neg_neg])

theorem OMA.partial_2 {n : ℕ} {m : ℝ} (hm : 1 < m)
    {u : RN n → ℝ} {g : Fin n → RN n → ℝ} (hw : IsW1m n m u g)
    {f : RN n → ℝ} (hf : ContDiffOn ℝ 1 f (unitBall n))
    (hu : u =ᵐ[volume.restrict (unitBall n)] f) (i : Fin n) :
    g i =ᵐ[volume.restrict (unitBall n)] fun x => fderiv ℝ f x (Pi.single i 1) := by
  let d := fun x => fderiv ℝ f x (Pi.single i 1)
  have ho : IsOpen (unitBall n) := by
    unfold unitBall eucNormSq
    exact isOpen_lt (by fun_prop) continuous_const
  have hd : ContinuousOn d (unitBall n) :=
    (hf.continuousOn_fderiv_of_isOpen ho le_rfl).clm_apply continuousOn_const
  have hg := (hw.2.1 i).locallyIntegrable (ENNReal.one_le_ofReal.mpr hm.le)
  have hl := (locallyIntegrableOn_of_locallyIntegrable_restrict hg).sub
    (hd.locallyIntegrableOn ho.measurableSet)
  suffices hh : ∀ᵐ x ∂volume, x ∈ unitBall n → (g i - d) x = 0 by
    rw [Filter.EventuallyEq, ae_restrict_iff' ho.measurableSet]
    filter_upwards [hh] with x hx h
    exact sub_eq_zero.mp (hx h)
  apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero hl
  intro φ hφ hc hs
  have ht : IsBallTestFun n φ := ⟨hφ,hc,hs⟩
  have he : (∫ x in unitBall n, g i x * φ x) = ∫ x in unitBall n, d x * φ x := by
    rw [hw.2.2 i φ ht, show (∫ x in unitBall n, d x * φ x) = _ from
      OMA.partial_1 f hf i φ ht]
    congr 1
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    rw [hx]
  have hi : Integrable (fun x => φ x * d x) volume := by
    apply (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) ?_).mp
    · exact (hφ.continuous.continuousOn.mul (hd.mono hs)).integrableOn_compact hc
    · intro x hx
      exact subset_tsupport φ (fun h => hx (by simp [h]))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := unitBall n)
    (fun x hx => by
      have hz : φ x = 0 := by
        by_contra hn
        exact hx (hs (subset_tsupport φ hn))
      simp [hz])]
  simp only [Pi.sub_apply, smul_eq_mul, mul_sub]
  rw [integral_sub (f := fun x => φ x * g i x) (hg.integrable_smul_left_of_hasCompactSupport hφ.continuous hc)
    hi.integrableOn, sub_eq_zero]
  simpa only [mul_comm] using he

theorem OMA.partial_3 {n : ℕ} {m : ℝ} (hm : 1 < m)
    {u : RN n → ℝ} {g : Fin n → RN n → ℝ} (hw : IsW1m n m u g)
    {f : RN n → ℝ} (hf : ContDiffOn ℝ 2 f (unitBall n))
    (hu : u =ᵐ[volume.restrict (unitBall n)] f) :
      ∃ (h : Fin n → Fin n → RN n → ℝ),
        (∀ (i j : Fin n) (K : Set (RN n)), IsCompact K → K ⊆ unitBall n →
          IntegrableOn (h i j) K volume) ∧
        (∀ i j : Fin n, HasWeakPartialBall (g i) (h i j) j) ∧
        (∀ (K : Set (RN n)), IsCompact K → K ⊆ unitBall n →
          IntegrableOn
            (fun x =>
              (1 + eucNorm (fun i => g i x)) ^ (m - 2) *
                ∑ i : Fin n, ∑ j : Fin n, (h i j x) ^ 2)
            K volume) := by
  have ho : IsOpen (unitBall n) := by
    unfold unitBall eucNormSq
    exact isOpen_lt (by fun_prop) continuous_const
  let d := fun (i : Fin n) x => fderiv ℝ f x (Pi.single i 1)
  have hd (i) : ContDiffOn ℝ 1 (d i) (unitBall n) :=
    (hf.fderiv_of_isOpen ho (m := 1) (by norm_num)).clm_apply contDiffOn_const
  have he (i) : g i =ᵐ[volume.restrict (unitBall n)] d i :=
    OMA.partial_2 hm hw (hf.of_le (by norm_num)) hu i
  let h := fun i (j : Fin n) x => fderiv ℝ (d i) x (Pi.single j 1)
  have hh (i j) : ContinuousOn (h i j) (unitBall n) :=
    ((hd i).continuousOn_fderiv_of_isOpen ho le_rfl).clm_apply continuousOn_const
  refine ⟨h, fun i j K hK hs => ((hh i j).mono hs).integrableOn_compact hK, ?_, ?_⟩
  · intro i j φ ht
    refine (OMA.partial_1 (d i) (hd i) j φ ht).trans ?_
    congr 1
    apply integral_congr_ae
    filter_upwards [he i] with x hx
    rw [hx]
  · intro K hK hs
    have hc : ContinuousOn (fun x => eucNorm (fun i => d i x)) (unitBall n) := by
      unfold eucNorm eucNormSq
      exact (continuousOn_finsetSum _ fun i _ => (hd i).continuousOn.pow 2).sqrt
    have hwgt := (continuousOn_const (c := (1 : ℝ)) |>.add hc).rpow_const
      (p := m - 2) (fun x _ => Or.inl (by simp only [Pi.add_apply, eucNorm]; positivity))
    have hsum : ContinuousOn (fun x => ∑ i, ∑ j, (h i j x)^2) (unitBall n) :=
      continuousOn_finsetSum _ fun i _ =>
        continuousOn_finsetSum _ fun j _ => (hh i j).pow 2
    apply (((hwgt.mul hsum).mono hs).integrableOn_compact hK).congr_fun_ae
    have hall : ∀ᵐ x ∂volume.restrict K, ∀ i, g i x = d i x :=
      ae_all_iff.mpr fun i => ae_mono (Measure.restrict_mono hs le_rfl) (he i)
    filter_upwards [hall] with x hx
    simp only [hx, Pi.mul_apply, Pi.add_apply]

