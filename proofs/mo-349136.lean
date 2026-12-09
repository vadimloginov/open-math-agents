import OMAStatements.S_mo_349136
import Mathlib

-- Problem: mo-349136
-- Upstream: https://mathoverflow.net/questions/349136
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux349136

open MeasureTheory ProbabilityTheory OMA.S_mo_349136

variable {X : Type*} [MeasurableSpace X]

lemma toReal_le_one (P : Measure X) [IsProbabilityMeasure P] (A : Set X) :
    (P A).toReal ≤ 1 := by
  have := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := P) (s := A))
  simpa using this

lemma abs_le_one (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (A : Set X) : |(P A).toReal - (Q A).toReal| ≤ 1 := by
  rw [abs_le]
  constructor <;>
    linarith [toReal_le_one P A, toReal_le_one Q A, ENNReal.toReal_nonneg (a := P A),
      ENNReal.toReal_nonneg (a := Q A)]

lemma le_tv (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {A : Set X} (hA : MeasurableSet A) : |(P A).toReal - (Q A).toReal| ≤ tv P Q :=
  le_ciSup (f := fun A : {A : Set X // MeasurableSet A} => |(P A.1).toReal - (Q A.1).toReal|)
    ⟨1, by rintro _ ⟨B, rfl⟩; exact abs_le_one P Q B.1⟩ ⟨A, hA⟩

lemma tv_le_one (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    tv P Q ≤ 1 := by
  have : Nonempty {A : Set X // MeasurableSet A} := ⟨⟨∅, MeasurableSet.empty⟩⟩
  exact ciSup_le fun A => abs_le_one P Q A.1

lemma le_dobrushin (K : Kernel X X) [IsMarkovKernel K] (x y : X) :
    tv (K x) (K y) ≤ dobrushin K :=
  le_ciSup (f := fun p : X × X => tv (K p.1) (K p.2))
    ⟨1, by rintro _ ⟨p, rfl⟩; exact tv_le_one _ _⟩ (x, y)

/-- The mixture kernel `(1-δ) δ_x + δ δ_0`. -/
noncomputable def mix {E : Type*} [MeasurableSpace E] [Zero E] (δ : ℝ) : Kernel E E where
  toFun x := ENNReal.ofReal (1 - δ) • Measure.dirac x + ENNReal.ofReal δ • Measure.dirac 0
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hs]
    exact ((measurable_one.indicator hs).const_mul _).add measurable_const

lemma mix_apply {E : Type*} [MeasurableSpace E] [Zero E] (δ : ℝ) (x : E) {A : Set E}
    (hA : MeasurableSet A) :
    mix δ x A = ENNReal.ofReal (1 - δ) * A.indicator 1 x + ENNReal.ofReal δ * A.indicator 1 0 := by
  change (ENNReal.ofReal (1 - δ) • Measure.dirac x + ENNReal.ofReal δ • Measure.dirac 0 : Measure E) A = _
  simp [Measure.dirac_apply' _ hA]

open Classical in
lemma mix_toReal {E : Type*} [MeasurableSpace E] [Zero E] {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1)
    (x : E) {A : Set E} (hA : MeasurableSet A) :
    (mix δ x A).toReal = (1 - δ) * (if x ∈ A then 1 else 0) + δ * (if (0 : E) ∈ A then 1 else 0) := by
  have h1' : 0 ≤ 1 - δ := by linarith
  rw [mix_apply δ x hA]
  by_cases hx : x ∈ A <;> by_cases h0A : (0 : E) ∈ A <;>
    simp [hx, h0A, ENNReal.toReal_add, ENNReal.toReal_ofReal, h0, h1']

end OMA.Aux349136

open MeasureTheory ProbabilityTheory OMA.S_mo_349136 OMA.Aux349136 in
theorem OMA.solution : type_of% @OMA.S_mo_349136.main := by
  intro E _ _ _ _ _ ε δ hε h0 h1
  have h1' : 0 ≤ 1 - δ := by linarith
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  constructor
  · have hM : IsMarkovKernel (mix δ : Kernel E E) := by
      refine ⟨fun x => ⟨?_⟩⟩
      rw [mix_apply δ x MeasurableSet.univ]
      simp only [Set.indicator_univ, Pi.one_apply, mul_one]
      rw [← ENNReal.ofReal_add h1' h0]
      simp
    refine ⟨mix δ, hM, ?_, ?_⟩
    · intro x
      have hm : MeasurableSet {y : E | ε < dist y x} :=
        (isOpen_lt continuous_const (continuous_id.dist continuous_const)).measurableSet
      rw [mix_apply δ x hm]
      have hx : x ∉ {y : E | ε < dist y x} := by simp [hε.le]
      rw [Set.indicator_of_notMem hx, mul_zero, zero_add]
      calc ENNReal.ofReal δ * Set.indicator {y : E | ε < dist y x} 1 0
          ≤ ENNReal.ofReal δ * 1 := by
            gcongr
            exact Set.indicator_le_self' (fun _ _ => zero_le) _
        _ = ENNReal.ofReal δ := mul_one _
    · apply le_antisymm
      · have := le_tv (mix δ v) (mix δ (0 : E)) (measurableSet_singleton v)
        rw [mix_toReal h0 h1 _ (measurableSet_singleton v),
          mix_toReal h0 h1 _ (measurableSet_singleton v)] at this
        simp only [Set.mem_singleton_iff, if_true, hv.symm, if_false] at this
        have h2 := le_dobrushin (mix δ) v (0 : E)
        have h3 : |1 - δ| = 1 - δ := abs_of_nonneg h1'
        simp at this
        linarith
      · have : Nonempty {A : Set E // MeasurableSet A} := ⟨⟨∅, MeasurableSet.empty⟩⟩
        refine ciSup_le fun p => ciSup_le fun A => ?_
        rw [mix_toReal h0 h1 _ A.2, mix_toReal h0 h1 _ A.2]
        rw [abs_le]
        split_ifs <;> constructor <;> linarith
  · rintro r ⟨K, hK, hloc, rfl⟩
    apply le_of_forall_pos_lt_add
    intro η hη
    set c : ℝ := 3 * ε / ‖v‖ with hc
    set x : ℕ → E := fun n => ((n : ℝ) * c) • v with hx
    set B : ℕ → Set E := fun n => Metric.closedBall (x n) ε with hB
    have hBm : ∀ n, MeasurableSet (B n) := fun n => Metric.isClosed_closedBall.measurableSet
    have hdist : ∀ n m : ℕ, n < m → 3 * ε ≤ dist (x n) (x m) := by
      intro n m hnm
      have hnm' : (n : ℝ) + 1 ≤ m := by exact_mod_cast hnm
      rw [dist_eq_norm, hx]
      simp only
      rw [← sub_smul, norm_smul, Real.norm_eq_abs, ← sub_mul, abs_mul, abs_sub_comm]
      have hcp : 0 < c := by positivity
      rw [abs_of_pos hcp, abs_of_nonneg (by linarith)]
      have : c * ‖v‖ = 3 * ε := by rw [hc]; field_simp
      nlinarith
    have hdisj : Pairwise (Function.onFun Disjoint B) := by
      have key : ∀ n m : ℕ, n < m → Disjoint (B n) (B m) := by
        intro n m hnm
        rw [Set.disjoint_left]
        intro y hy1 hy2
        have h1 : dist y (x n) ≤ ε := hy1
        have h2 : dist y (x m) ≤ ε := hy2
        have := dist_triangle_left (x n) (x m) y
        have := hdist n m hnm
        linarith
      intro n m hnm
      rcases Nat.lt_or_gt_of_ne hnm with h | h
      · exact key n m h
      · exact (key m n h).symm
    have hsum : ∑' n, K (x 0) (B n) ≤ 1 :=
      (tsum_meas_le_meas_iUnion_of_disjoint _ hBm hdisj).trans prob_le_one
    have htend := ENNReal.tendsto_atTop_zero_of_tsum_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top hsum)
    have htend' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend
    have hev := htend'.eventually (gt_mem_nhds (show (0 : ENNReal).toReal < η by simpa using hη))
    obtain ⟨n, hn⟩ := hev.exists
    simp only [Function.comp_apply] at hn
    have hbig : 1 - δ ≤ (K (x n) (B n)).toReal := by
      have hcompl : (B n)ᶜ = {y | ε < dist y (x n)} := by
        ext y; simp [hB, Metric.mem_closedBall]
      have hadd := prob_add_prob_compl (μ := K (x n)) (hBm n)
      have hadd' : (K (x n) (B n)).toReal + (K (x n) (B n)ᶜ).toReal = 1 := by
        rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hadd]; simp
      have hle : (K (x n) (B n)ᶜ).toReal ≤ δ := by
        rw [hcompl]; exact ENNReal.toReal_le_of_le_ofReal h0 (hloc (x n))
      linarith
    have h3 := le_tv (K (x n)) (K (x 0)) (hBm n)
    have h4 := le_dobrushin K (x n) (x 0)
    have h5 := le_abs_self ((K (x n) (B n)).toReal - (K (x 0) (B n)).toReal)
    linarith
