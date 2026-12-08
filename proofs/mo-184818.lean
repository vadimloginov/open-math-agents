import OMAStatements.S_mo_184818
import Mathlib

-- Problem: mo-184818
-- Upstream: https://mathoverflow.net/questions/184818
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


open MeasureTheory ProbabilityTheory

namespace OMA.Aux184818


lemma gauss_int_iff (m : ℝ) {v : NNReal} (hv : v ≠ 0) (f : ℝ → ℝ) :
    Integrable f (gaussianReal m v) ↔ Integrable (fun x => f x * gaussianPDFReal m v x) := by
  rw [gaussianReal_of_var_ne_zero _ hv,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simp only [toReal_gaussianPDF, smul_eq_mul, mul_comm]

lemma mom1_int (m : ℝ) {v : NNReal} (hv : v ≠ 0) :
    Integrable (fun x => x * gaussianPDFReal m v x) := by
  rw [← gauss_int_iff m hv]
  exact (memLp_id_gaussianReal (μ := m) (v := v) 1).integrable le_rfl

lemma mom2_int (m : ℝ) {v : NNReal} (hv : v ≠ 0) :
    Integrable (fun x => x ^ 2 * gaussianPDFReal m v x) := by
  rw [← gauss_int_iff m hv]
  exact (memLp_id_gaussianReal (μ := m) (v := v) 2).integrable_sq

lemma mom1 (m : ℝ) {v : NNReal} (hv : v ≠ 0) :
    ∫ x, x * gaussianPDFReal m v x = m := by
  have := integral_id_gaussianReal (μ := m) (v := v)
  rw [integral_gaussianReal_eq_integral_smul hv] at this
  simpa [smul_eq_mul, mul_comm] using this

lemma mom2 (m : ℝ) {v : NNReal} (hv : v ≠ 0) :
    ∫ x, x ^ 2 * gaussianPDFReal m v x = m ^ 2 + v := by
  have h := variance_eq_sub (memLp_id_gaussianReal (μ := m) (v := v) 2)
  rw [variance_id_gaussianReal] at h
  have h1 := integral_id_gaussianReal (μ := m) (v := v)
  have h2 : ∫ x, (id ^ 2 : ℝ → ℝ) x ∂gaussianReal m v = ∫ x, x ^ 2 * gaussianPDFReal m v x := by
    rw [integral_gaussianReal_eq_integral_smul hv]
    simp [smul_eq_mul, mul_comm]
  have h3 : ∫ x, id x ∂gaussianReal m v = m := h1
  rw [h2, h3] at h
  linarith

noncomputable def K (μ σ sμ sσ x : ℝ) (p : ℝ × ℝ) : ℝ :=
    (1 / (|p.2| * Real.sqrt (2 * Real.pi))) * (1 / (sμ * Real.sqrt (2 * Real.pi))) *
      (1 / (sσ * Real.sqrt (2 * Real.pi))) *
      Real.exp (-(x - p.1) ^ 2 / (2 * p.2 ^ 2)) * Real.exp (-(p.1 - μ) ^ 2 / (2 * sμ ^ 2)) *
      Real.exp (-(p.2 - σ) ^ 2 / (2 * sσ ^ 2))

lemma mixPDF_eq (μ σ sμ sσ x : ℝ) :
    OMA.S_mo_184818.mixPDF μ σ sμ sσ x = ∫ p, K μ σ sμ sσ x p := rfl

lemma measurable_K (μ σ sμ sσ : ℝ) :
    Measurable (fun q : ℝ × (ℝ × ℝ) => K μ σ sμ sσ q.1 q.2) := by
  unfold K; fun_prop

noncomputable def G (x : ℝ) (p : ℝ × ℝ) : ℝ := gaussianPDFReal p.1 (p.2 ^ 2).toNNReal x

noncomputable def W (μ σ sμ sσ : ℝ) (p : ℝ × ℝ) : ℝ :=
  gaussianPDFReal μ (sμ ^ 2).toNNReal p.1 * gaussianPDFReal σ (sσ ^ 2).toNNReal p.2

lemma K_eq {μ σ sμ sσ : ℝ} (hμ : 0 < sμ) (hσ : 0 < sσ) (x : ℝ) (p : ℝ × ℝ) :
    K μ σ sμ sσ x p = G x p * W μ σ sμ sσ p := by
  simp only [K, G, W, gaussianPDFReal, Real.coe_toNNReal _ (sq_nonneg _),
    Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_pos hμ, abs_of_pos hσ]
  ring

lemma K_nonneg {μ σ sμ sσ : ℝ} (hμ : 0 < sμ) (hσ : 0 < sσ) (x : ℝ) (p : ℝ × ℝ) :
    0 ≤ K μ σ sμ sσ x p := by
  rw [K_eq hμ hσ, G, W]
  have := gaussianPDFReal_nonneg p.1 (p.2 ^ 2).toNNReal x
  have := gaussianPDFReal_nonneg μ (sμ ^ 2).toNNReal p.1
  have := gaussianPDFReal_nonneg σ (sσ ^ 2).toNNReal p.2
  positivity

lemma G_zero (x : ℝ) (p : ℝ × ℝ) (h : p.2 = 0) : G x p = 0 := by
  simp [G, h]

lemma v_ne {s : ℝ} (h : s ≠ 0) : (s ^ 2).toNNReal ≠ 0 := by
  intro h'
  rw [Real.toNNReal_eq_zero] at h'
  have : 0 < s ^ 2 := by positivity
  linarith

lemma ae_ne : ∀ᵐ p : ℝ × ℝ, p.2 ≠ 0 := by
  have : (volume : Measure (ℝ × ℝ)) {p | p.2 = 0} = 0 := by
    have hs : {p : ℝ × ℝ | p.2 = 0} = Set.univ ×ˢ {0} := by ext p; simp
    rw [hs, Measure.volume_eq_prod, Measure.prod_prod]; simp
  rw [ae_iff]; simpa using this

/-- generic transfer lemma -/
lemma transfer {μ σ sμ sσ : ℝ} (hμ : 0 < sμ) (hσ : 0 < sσ) (a : ℝ → ℝ) (M : ℝ × ℝ → ℝ)
    (h1 : ∀ p : ℝ × ℝ, p.2 ≠ 0 → ∫ x, a x * G x p = M p)
    (h2 : Integrable (fun q : ℝ × (ℝ × ℝ) => a q.1 * K μ σ sμ sσ q.1 q.2)) :
    Integrable (fun x => a x * OMA.S_mo_184818.mixPDF μ σ sμ sσ x) ∧
    ∫ x, a x * OMA.S_mo_184818.mixPDF μ σ sμ sσ x = ∫ p, M p * W μ σ sμ sσ p := by
  rw [Measure.volume_eq_prod] at h2
  have e : (fun x => a x * OMA.S_mo_184818.mixPDF μ σ sμ sσ x) =
      fun x => ∫ p, a x * K μ σ sμ sσ x p := by
    funext x; rw [mixPDF_eq, integral_const_mul]
  rw [e]
  refine ⟨h2.integral_prod_left, ?_⟩
  rw [integral_integral_swap (f := fun x p => a x * K μ σ sμ sσ x p) h2]
  apply integral_congr_ae
  filter_upwards [ae_ne] with p hp
  simp only [K_eq hμ hσ, ← mul_assoc]
  rw [integral_mul_const, h1 p hp]

lemma int_even {μ σ sμ sσ : ℝ} (hμ : 0 < sμ) (hσ : 0 < sσ) (a : ℝ → ℝ) (M : ℝ × ℝ → ℝ)
    (ha : Measurable a) (ha0 : ∀ x, 0 ≤ a x)
    (h1 : ∀ p : ℝ × ℝ, p.2 ≠ 0 → Integrable (fun x => a x * G x p) ∧ ∫ x, a x * G x p = M p)
    (hM : Integrable (fun p => M p * W μ σ sμ sσ p)) :
    Integrable (fun q : ℝ × (ℝ × ℝ) => a q.1 * K μ σ sμ sσ q.1 q.2) := by
  rw [Measure.volume_eq_prod]
  have hmeas : AEStronglyMeasurable (fun q : ℝ × (ℝ × ℝ) => a q.1 * K μ σ sμ sσ q.1 q.2)
      (volume.prod volume) :=
    ((ha.comp measurable_fst).mul (measurable_K μ σ sμ sσ)).aestronglyMeasurable
  rw [integrable_prod_iff' hmeas]
  constructor
  · filter_upwards [ae_ne] with p hp
    simp only [K_eq hμ hσ, ← mul_assoc]
    exact (h1 p hp).1.mul_const _
  · refine hM.congr ?_
    filter_upwards [ae_ne] with p hp
    rw [← (h1 p hp).2, ← integral_mul_const]
    congr 1; funext x
    rw [Real.norm_of_nonneg (mul_nonneg (ha0 x) (K_nonneg hμ hσ x p)), K_eq hμ hσ, mul_assoc]

end OMA.Aux184818

open OMA.Aux184818 in
theorem OMA.solution : type_of% @OMA.S_mo_184818.main := by
  intro μ σ sμ sσ hμ hσ
  have hv1 : (sμ ^ 2).toNNReal ≠ 0 := v_ne hμ.ne'
  have hv2 : (sσ ^ 2).toNNReal ≠ 0 := v_ne hσ.ne'
  have c1 : (((sμ ^ 2).toNNReal : NNReal) : ℝ) = sμ ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  have c2 : (((sσ ^ 2).toNNReal : NNReal) : ℝ) = sσ ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  set φ₁ := gaussianPDFReal μ (sμ ^ 2).toNNReal with hφ₁
  set φ₂ := gaussianPDFReal σ (sσ ^ 2).toNNReal with hφ₂
  have hW : ∀ p : ℝ × ℝ, W μ σ sμ sσ p = φ₁ p.1 * φ₂ p.2 := fun p => rfl
  have i1 : Integrable φ₁ := integrable_gaussianPDFReal _ _
  have i2 : Integrable φ₂ := integrable_gaussianPDFReal _ _
  have n1 : ∫ x, φ₁ x = 1 := integral_gaussianPDFReal_eq_one _ hv1
  have n2 : ∫ x, φ₂ x = 1 := integral_gaussianPDFReal_eq_one _ hv2
  -- inner moments
  have g0 : ∀ p : ℝ × ℝ, p.2 ≠ 0 →
      Integrable (fun x => (fun _ => (1 : ℝ)) x * G x p) ∧
        ∫ x, (fun _ => (1 : ℝ)) x * G x p = (fun _ => (1 : ℝ)) p := by
    intro p hp
    simp only [one_mul, G]
    exact ⟨integrable_gaussianPDFReal _ _, integral_gaussianPDFReal_eq_one _ (v_ne hp)⟩
  have g1 : ∀ p : ℝ × ℝ, p.2 ≠ 0 → ∫ x, x * G x p = p.1 := by
    intro p hp
    simp only [G]
    exact mom1 _ (v_ne hp)
  have g2 : ∀ p : ℝ × ℝ, p.2 ≠ 0 →
      Integrable (fun x => x ^ 2 * G x p) ∧ ∫ x, x ^ 2 * G x p = p.1 ^ 2 + p.2 ^ 2 := by
    intro p hp
    simp only [G]
    refine ⟨mom2_int _ (v_ne hp), ?_⟩
    rw [mom2 _ (v_ne hp), Real.coe_toNNReal _ (sq_nonneg _)]
  -- outer integrability
  have hM0 : Integrable (fun p : ℝ × ℝ => (fun _ => (1 : ℝ)) p * W μ σ sμ sσ p) := by
    simp only [one_mul, hW]
    rw [Measure.volume_eq_prod]
    exact i1.mul_prod i2
  have hA : Integrable (fun p : ℝ × ℝ => (p.1 ^ 2 * φ₁ p.1) * φ₂ p.2) := by
    rw [Measure.volume_eq_prod]; exact (mom2_int μ hv1).mul_prod i2
  have hB : Integrable (fun p : ℝ × ℝ => φ₁ p.1 * (p.2 ^ 2 * φ₂ p.2)) := by
    rw [Measure.volume_eq_prod]; exact i1.mul_prod (mom2_int σ hv2)
  have hM2 : Integrable (fun p : ℝ × ℝ => (p.1 ^ 2 + p.2 ^ 2) * W μ σ sμ sσ p) := by
    refine (hA.add hB).congr (ae_of_all _ fun p => ?_)
    simp only [hW, Pi.add_apply]; ring
  have I0 := int_even hμ hσ (fun _ => (1 : ℝ)) _ measurable_const (fun _ => zero_le_one) g0 hM0
  have I2 := int_even hμ hσ (fun x => x ^ 2) (fun p => p.1 ^ 2 + p.2 ^ 2) (by fun_prop)
    (fun x => sq_nonneg x) g2 hM2
  have I1 : Integrable (fun q : ℝ × (ℝ × ℝ) => q.1 * K μ σ sμ sσ q.1 q.2) := by
    refine (I0.add I2).mono' ?_ (ae_of_all _ fun q => ?_)
    · exact (measurable_fst.mul (measurable_K μ σ sμ sσ)).aestronglyMeasurable
    · have hK := K_nonneg (μ := μ) (σ := σ) hμ hσ q.1 q.2
      have hx : |q.1| ≤ 1 + q.1 ^ 2 := by nlinarith [sq_abs q.1, abs_nonneg q.1]
      simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg hK]
      nlinarith
  obtain ⟨T0i, T0⟩ := transfer hμ hσ (fun _ => (1 : ℝ)) _ (fun p hp => (g0 p hp).2) I0
  obtain ⟨T1i, T1⟩ := transfer hμ hσ (fun x => x) (fun p => p.1) g1 I1
  obtain ⟨T2i, T2⟩ := transfer hμ hσ (fun x => x ^ 2) _ (fun p hp => (g2 p hp).2) I2
  simp only [one_mul] at T0i T0
  refine ⟨fun x => ?_, T0i, ?_, T1i, ?_, T2i, ?_⟩
  · rw [mixPDF_eq]; exact integral_nonneg (K_nonneg hμ hσ x)
  · rw [T0]; simp only [hW]
    rw [Measure.volume_eq_prod, integral_prod_mul, n1, n2, mul_one]
  · rw [T1]; simp only [hW]
    have : ∀ p : ℝ × ℝ, p.1 * (φ₁ p.1 * φ₂ p.2) = (p.1 * φ₁ p.1) * φ₂ p.2 := fun p => by ring
    simp only [this]
    rw [Measure.volume_eq_prod, integral_prod_mul (fun x => x * φ₁ x), n2, mom1 μ hv1, mul_one]
  · rw [T2]
    have : ∀ p : ℝ × ℝ, (p.1 ^ 2 + p.2 ^ 2) * W μ σ sμ sσ p =
        (p.1 ^ 2 * φ₁ p.1) * φ₂ p.2 + φ₁ p.1 * (p.2 ^ 2 * φ₂ p.2) := fun p => by
      simp only [hW]; ring
    simp only [this]
    rw [integral_add hA hB, Measure.volume_eq_prod, integral_prod_mul (fun x => x ^ 2 * φ₁ x),
      integral_prod_mul φ₁ (fun x => x ^ 2 * φ₂ x), n1, n2, mom2 μ hv1, mom2 σ hv2, c1, c2]
    ring
