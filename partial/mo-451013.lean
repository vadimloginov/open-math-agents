import OMAStatements.S_mo_451013
import Mathlib
-- ID: mo-451013
-- UTC: 2026-12-23T15:32:01Z
-- SHA: 9cccec1f64a3c91ffd7012ca7795a85b8974d6ad
-- Model: GPT-6
-- Missing: regularity with strictly positive small energy.
open MeasureTheory OMA.S_mo_451013
open scoped ContDiff RealInnerProductSpace
theorem OMA.partial_1 {n L : ℕ} {Ω : Set (Space n)} {T : ℝ}
    {N : Set (Amb L)} {proj : Amb L → Amb L}
    {u ut : ℝ × Space n → Amb L} {du : ℝ × Space n → Fin n → Amb L}
    (h : IsWeakHMHF n L Ω T N proj u ut du)
    {C : Set (ℝ × Space n)} (ho : IsOpen C) (hs : C ⊆ Set.Ioo 0 T ×ˢ Ω)
    (he : (∫ z in C, ∑ i, ‖du z i‖ ^ 2) ≤ 0) :
    ∀ᵐ z ∂volume.restrict C, ut z = 0 ∧ ∀ i, du z i = 0 := by
  let Q := Set.Ioo 0 T ×ˢ Ω
  rcases h with ⟨_, _, ht, hd, _, _, hp⟩
  have hi : Integrable (fun z => ∑ i, ‖du z i‖ ^ 2) (volume.restrict C) := by
    apply integrable_finsetSum
    intro i _
    have h2 : MemLp (fun z => du z i) (↑(2 : ℕ)) (volume.restrict Q) := by simpa using hd i
    exact (h2.integrable_norm_pow (by decide)).mono_measure (Measure.restrict_mono hs le_rfl)
  have hn : ∀ z, 0 ≤ ∑ i, ‖du z i‖ ^ 2 := fun z => by positivity
  have hz := (integral_eq_zero_iff_of_nonneg hn hi).mp (le_antisymm he (integral_nonneg hn))
  have hd0 : ∀ᵐ z ∂volume.restrict C, ∀ i, du z i = 0 := by
    filter_upwards [hz] with z hz i
    have hh := Finset.single_le_sum (f := fun j => ‖du z j‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    change ∑ j, ‖du z j‖ ^ 2 = 0 at hz
    exact norm_eq_zero.mp (by nlinarith)
  have ht0 : ∀ᵐ z ∂volume.restrict C, ut z = 0 := by
    rw [← Measure.restrict_restrict_of_subset hs, ae_restrict_iff' ho.measurableSet]
    apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((ht.locallyIntegrable (by norm_num)).locallyIntegrableOn C)
    intro g hg hc hgC
    have hi' : Integrable (fun z => g z • ut z) (volume.restrict Q) :=
      (ht.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hg.continuous hc
    suffices ∀ a : Amb L, inner ℝ a (∫ z in Q, g z • ut z) = 0 from
      inner_self_eq_zero.mp (this _)
    intro a
    rw [← integral_inner hi']
    let φ := fun z => g z • a
    have hf : tsupport φ ⊆ C := (tsupport_smul_subset_left g (fun _ => a)).trans hgC
    have eq := hp φ (hg.smul contDiff_const) (hc.smul_right (f' := fun _ => a)) (hf.trans hs)
    refine Eq.trans ?_ (eq.trans ?_)
    · apply integral_congr_ae
      filter_upwards [(ae_restrict_iff' ho.measurableSet).mp hd0 |>.filter_mono
        (ae_mono (Measure.restrict_le_self (μ := volume) (s := Q)))] with z hz
      by_cases h : z ∈ C
      · simp [φ, hz h, real_inner_smul_right, real_inner_comm a]
      · have d : fderiv ℝ φ z = 0 := fderiv_of_notMem_tsupport ℝ (fun hz => h (hf hz))
        simp [dx, d]
        simp [φ, real_inner_smul_right, real_inner_comm a]
    · apply integral_eq_zero_of_ae
      filter_upwards [(ae_restrict_iff' ho.measurableSet).mp hd0 |>.filter_mono
        (ae_mono (Measure.restrict_le_self (μ := volume) (s := Q)))] with z hz
      by_cases h : z ∈ C
      · simp [hz h, negSFF]
      · simp [image_eq_zero_of_notMem_tsupport (show z ∉ tsupport φ from fun hz => h (hf hz))]
  exact ht0.and hd0
#print axioms OMA.partial_1
