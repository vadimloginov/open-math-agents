import OMAStatements.S_mo_163495
import Mathlib

-- Problem: mo-163495
-- Upstream: https://mathoverflow.net/questions/163495
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.P163495
open MeasureTheory Set Topology
open scoped ContDiff ENNReal
open OMA.S_mo_163495

lemma second_test (g g' : ℝ → ℝ) (L : ℝ) (h1 : ∀ s, HasDerivAt g (g' s) s)
    (h2 : HasDerivAt g' L 0) (hm : IsLocalMin g 0) : 0 ≤ L := by
  by_contra hL
  have hL : L < 0 := not_le.mp hL
  have e1 : deriv g = g' := funext fun s => (h1 s).deriv
  have h0 : g' 0 = 0 := hm.hasDerivAt_eq_zero (h1 0)
  have hM : IsLocalMax g 0 := isLocalMax_of_deriv_deriv_neg
    (by rw [e1, h2.deriv]; exact hL) (by rw [e1, h0]) (h1 0).continuousAt
  have hc : g =ᶠ[𝓝 0] fun _ => g 0 := by
    filter_upwards [hm, hM] with s a b using le_antisymm b a
  have hd := hc.deriv
  rw [e1] at hd
  have h3 := hd.deriv_eq
  rw [h2.deriv] at h3
  simp at h3
  linarith

lemma dsmooth {n : ℕ} (ψ : Eucl n → ℝ) (hψ : ContDiff ℝ ∞ ψ) (e : Eucl n) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ ψ x e) :=
  (hψ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma shift_deriv {n : ℕ} (μ : Measure (Eucl n)) (f : Eucl n → ℝ) (hf : Integrable f μ)
    (ψ : Eucl n → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (e : Eucl n) (s : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ x, f x * ψ (x - s • e) ∂μ)
      (-∫ x, f x * fderiv ℝ ψ (x - s • e) e ∂μ) s := by
  have hcd : Continuous (fun x => fderiv ℝ ψ x e) := (dsmooth ψ hψ e).continuous
  have hcs : HasCompactSupport (fun x => fderiv ℝ ψ x e) := hc.fderiv_apply (𝕜 := ℝ) e
  obtain ⟨C, hC⟩ := hcd.bounded_above_of_compact_support hcs
  obtain ⟨C0, hC0⟩ := hψ.continuous.bounded_above_of_compact_support hc
  rw [← integral_neg]
  have hsub : ∀ r : ℝ, Continuous (fun x : Eucl n => x - r • e) := fun r => by fun_prop
  have hmeas : ∀ r : ℝ, AEStronglyMeasurable (fun x => f x * ψ (x - r • e)) μ := fun r =>
    hf.aestronglyMeasurable.mul (hψ.continuous.comp (hsub r)).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (r : ℝ) x => f x * ψ (x - r • e))
    (F' := fun r x => -(f x * fderiv ℝ ψ (x - r • e) e)) (bound := fun x => ‖f x‖ * C)
    (Metric.ball_mem_nhds s one_pos) (Filter.Eventually.of_forall hmeas) ?_ ?_ ?_ ?_ ?_).2
  · refine (hf.norm.mul_const C0).mono' (hmeas s) (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC0 _) (norm_nonneg _)
  · exact (hf.aestronglyMeasurable.mul (hcd.comp (hsub s)).aestronglyMeasurable).neg
  · refine Filter.Eventually.of_forall fun x r _ => ?_
    rw [norm_neg, norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  · exact hf.norm.mul_const C
  · refine Filter.Eventually.of_forall fun x r _ => ?_
    have h1 : HasDerivAt (fun r : ℝ => x - r • e) (-e) r := by
      simpa using ((hasDerivAt_id r).smul_const e).const_sub x
    have h2 := ((hψ.differentiable (by simp)) (x - r • e)).hasFDerivAt.comp_hasDerivAt r h1
    have h3 := h2.const_mul (f x)
    simpa using h3

lemma functional {n : ℕ} (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] (Ω : Set (Eucl n)) (ψ : Eucl n → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ∃ L : LpOn p Ω →L[ℝ] ℝ, ∀ f : LpOn p Ω, L f = ∫ x in Ω, f x * ψ x := by
  haveI := ENNReal.HolderConjugate.inv_one_sub_inv' hp.out
  haveI : Fact (1 ≤ (1 - p⁻¹)⁻¹) := by simp [fact_iff]
  have hm : MemLp ψ ((1 - p⁻¹)⁻¹) (volume.restrict Ω) :=
    hψ.continuous.memLp_of_hasCompactSupport hc
  refine ⟨((ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume.restrict Ω) p (1 - p⁻¹)⁻¹).flip
    (hm.toLp ψ), fun f => ?_⟩
  rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hm.coeFn_toLp] with x hx
  rw [hx]; rfl

lemma lp_int {n : ℕ} {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] {Ω : Set (Eucl n)} (f : LpOn p Ω)
    (ψ : Eucl n → ℝ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun x => f x * ψ x) (volume.restrict Ω) := by
  have h := ((Lp.memLp f).locallyIntegrable hp.out).integrable_smul_left_of_hasCompactSupport hψ hc
  simpa [mul_comm] using h

lemma to_ball {n : ℕ} {p : ℝ≥0∞} (Ω B : Set (Eucl n)) (hΩ : IsOpen Ω)
    (hB : B ⊆ Ω) (U : LpOn p Ω) (u : Eucl n → ℝ) (hu : ∀ᵐ x ∂(volume.restrict Ω), U x = u x)
    (χ : Eucl n → ℝ) (hχ : tsupport χ ⊆ B) :
    ∫ x in B, u x * χ x = ∫ x in Ω, U x * χ x := by
  rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ.measurableSet hB]
  · apply integral_congr_ae
    filter_upwards [hu] with x hx
    rw [hx]
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport fun h => hx.2 (hχ h), mul_zero]

lemma test_ineq {n : ℕ} {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (Ω B : Set (Eucl n)) (hΩ : IsOpen Ω)
    (hB : B ⊆ Ω) (c : Eucl n → ℝ) (M : ℝ) (hM : ∀ x ∈ B, |c x| ≤ M)
    (U V : LpOn p Ω) (D : Fin n → LpOn p Ω) (H : Fin n → Fin n → LpOn p Ω) (u : Eucl n → ℝ)
    (hW : IsW2 Ω U D H) (hu : ∀ᵐ x ∂(volume.restrict Ω), U x = u x)
    (hin : ∀ᵐ x ∂(volume.restrict Ω), (∑ i, H i i x) + c x * u x - V x ≤ 0)
    (hpos : ∀ x ∈ Ω, 0 < u x) (ψ : Eucl n → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ B) (h0 : ∀ x, 0 ≤ ψ x) :
    (∑ i, ∫ x in B, u x * fderiv ℝ (fun z => fderiv ℝ ψ z (basisVec i)) x (basisVec i))
      - (∫ x in Ω, V x * ψ x) - M * (∫ x in B, u x * ψ x) ≤ 0 := by
  have key := to_ball Ω B hΩ hB U u hu
  have hd1 : ∀ i : Fin n, tsupport (fun z => fderiv ℝ ψ z (basisVec i)) ⊆ tsupport ψ :=
    fun i => tsupport_fderiv_apply_subset ℝ _
  have e1 : ∀ i : Fin n, ∫ x in B, u x * fderiv ℝ (fun z => fderiv ℝ ψ z (basisVec i)) x (basisVec i)
      = ∫ x in Ω, H i i x * ψ x := by
    intro i
    rw [key _ ((tsupport_fderiv_apply_subset ℝ _).trans ((hd1 i).trans hs))]
    rw [hW.first i _ (dsmooth ψ hψ _) (hc.fderiv_apply (𝕜 := ℝ) _) ((hd1 i).trans (hs.trans hB)),
      hW.second i i ψ hψ hc (hs.trans hB), neg_neg]
  have i1 : Integrable (fun x => ∑ i, H i i x * ψ x) (volume.restrict Ω) :=
    integrable_finsetSum _ (fun i _ => lp_int (H i i) ψ hψ.continuous hc)
  have i2 := lp_int V ψ hψ.continuous hc
  have i3 : Integrable (fun x => (∑ i, H i i x * ψ x) - V x * ψ x) (volume.restrict Ω) := i1.sub i2
  have i4 : Integrable (fun x => M * (U x * ψ x)) (volume.restrict Ω) :=
    (lp_int U ψ hψ.continuous hc).const_mul M
  rw [Finset.sum_congr rfl fun i _ => e1 i, key ψ hs,
    ← integral_finsetSum _ (fun i _ => lp_int (H i i) ψ hψ.continuous hc), ← integral_const_mul,
    ← integral_sub i1 i2, ← integral_sub i3 i4]
  apply integral_nonpos_of_ae
  filter_upwards [hu, hin, ae_restrict_mem hΩ.measurableSet] with x h1 h2 h3
  simp only [Pi.zero_apply]
  rw [h1, ← Finset.sum_mul]
  by_cases hx : x ∈ B
  · have a1 := hpos x h3
    have a2 := abs_le.mp (hM x hx)
    have a3 : 0 ≤ (c x + M) * u x := mul_nonneg (by linarith [a2.1]) a1.le
    have a4 : ((∑ i, H i i x) - V x - M * u x) * ψ x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (h0 x)
    linarith
  · rw [image_eq_zero_of_notMem_tsupport fun h => hx (hs h)]
    simp

/-- second derivative of the barrier along a line -/
lemma barrier_line (α A a : ℝ) :
    (∀ s, HasDerivAt (fun s : ℝ => Real.exp (-α * (A + 2 * s * a + s ^ 2)))
      (Real.exp (-α * (A + 2 * s * a + s ^ 2)) * (-α * (2 * a + 2 * s))) s) ∧
    HasDerivAt (fun s : ℝ => Real.exp (-α * (A + 2 * s * a + s ^ 2)) * (-α * (2 * a + 2 * s)))
      (Real.exp (-α * A) * (4 * α ^ 2 * a ^ 2 - 2 * α)) 0 := by
  have h1 : ∀ s, HasDerivAt (fun s : ℝ => Real.exp (-α * (A + 2 * s * a + s ^ 2)))
      (Real.exp (-α * (A + 2 * s * a + s ^ 2)) * (-α * (2 * a + 2 * s))) s := by
    intro s
    have hp : HasDerivAt (fun s : ℝ => A + 2 * s * a + s ^ 2) (2 * a + 2 * s) s := by
      have h := ((((hasDerivAt_id' s).const_mul 2).mul_const a).const_add A).add (hasDerivAt_pow 2 s)
      exact h.congr_deriv (by norm_num)
    exact (hp.const_mul (-α)).exp
  refine ⟨h1, ?_⟩
  have hq : HasDerivAt (fun s : ℝ => -α * (2 * a + 2 * s)) (-α * (2 * 1)) 0 :=
    (((hasDerivAt_id' (0:ℝ)).const_mul 2).const_add (2 * a)).const_mul (-α)
  refine ((h1 0).mul hq).congr_deriv ?_
  have e : A + 2 * 0 * a + 0 ^ 2 = A := by ring
  rw [e]
  ring

lemma time_min (g : ℝ → ℝ) (L α K ε b A t0 t1 : ℝ) (h3 : HasDerivWithinAt g L (Icc 0 t1) t1)
    (h1 : 0 < t1) (hmin : IsMinOn (fun t => g t - ε * (Real.exp (-α * (A + K * (t0 - t))) - b))
      (Icc 0 t1) t1) : L ≤ ε * (α * K * Real.exp (-α * (A + K * (t0 - t1)))) := by
  have h4 : HasDerivAt (fun t : ℝ => ε * (Real.exp (-α * (A + K * (t0 - t))) - b))
      (ε * (α * K * Real.exp (-α * (A + K * (t0 - t1))))) t1 := by
    have := ((((((hasDerivAt_id' t1).const_sub t0).const_mul K).const_add
      A).const_mul (-α)).exp.sub_const b).const_mul ε
    exact this.congr_deriv (by ring)
  have h8 : (0:ℝ) - t1 ∈ posTangentConeAt (Icc 0 t1) t1 :=
    sub_mem_posTangentConeAt_of_segment_subset (by rw [segment_symm, segment_eq_Icc h1.le])
  have h9 := hmin.localize.hasFDerivWithinAt_nonneg
    (h3.sub h4.hasDerivWithinAt).hasFDerivWithinAt h8
  have h10 : 0 ≤ (0 - t1) * (L - ε * (α * K * Real.exp (-α * (A + K * (t0 - t1))))) := by
    simpa using h9
  nlinarith

lemma space_min {n : ℕ} (μ : Measure (Eucl n)) (f : Eucl n → ℝ) (hf : Integrable f μ)
    (ψ : Eucl n → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (e : Eucl n)
    (α A a κ ε b : ℝ) (hlm : IsLocalMin (fun s : ℝ => (∫ x, f x * ψ (x - s • e) ∂μ) -
      ε * (Real.exp (-α * (A + 2 * s * a + s ^ 2)) * κ - b)) 0) :
    ε * (Real.exp (-α * A) * κ * (4 * α ^ 2 * a ^ 2 - 2 * α)) ≤
      ∫ x, f x * fderiv ℝ (fun z => fderiv ℝ ψ z e) x e ∂μ := by
  obtain ⟨b1, b2⟩ := barrier_line α A a
  have g1 := fun s => shift_deriv μ f hf ψ hψ hc e s
  have g2 := (shift_deriv μ f hf _ (dsmooth ψ hψ e) (hc.fderiv_apply (𝕜 := ℝ) e) e 0).neg
  have k1 := fun s => (g1 s).sub ((((b1 s).mul_const κ).sub_const b).const_mul ε)
  have k2 := g2.sub ((b2.mul_const κ).const_mul ε)
  have fin := second_test _ _ _ k1 k2 hlm
  simp only [zero_smul, sub_zero, neg_neg] at fin
  linarith

lemma ball_approx {n : ℕ} (B : Set (Eucl n)) (hB : MeasurableSet B) (f ψ : Eucl n → ℝ) (z : Eucl n)
    (κ : ℝ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hs : ∀ x, x ∉ B → ψ x = 0)
    (h0 : ∀ x, 0 ≤ ψ x) (h1 : ∫ x, ψ x = 1) (hf : Integrable (fun x => f x * ψ x) (volume.restrict B))
    (hk : ∀ x ∈ B, ψ x ≠ 0 → |f x - f z| ≤ κ) : |(∫ x in B, f x * ψ x) - f z| ≤ κ := by
  have hi : Integrable ψ (volume.restrict B) := (hψ.integrable_of_hasCompactSupport hc).restrict
  have h2 : ∫ x in B, ψ x = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hs, h1]
  have e : (∫ x in B, f x * ψ x) - f z = ∫ x in B, (f x - f z) * ψ x := by
    simp_rw [sub_mul]
    rw [integral_sub hf (hi.const_mul _), integral_const_mul, h2, mul_one]
  rw [e, ← Real.norm_eq_abs]
  calc _ ≤ ∫ x in B, κ * ψ x := by
        apply norm_integral_le_of_norm_le (hi.const_mul κ)
        filter_upwards [ae_restrict_mem hB] with x hx
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (h0 x)]
        by_cases h : ψ x = 0
        · simp [h]
        · exact mul_le_mul_of_nonneg_right (hk x hx h) (h0 x)
    _ = κ := by rw [integral_const_mul, h2, mul_one]

lemma norm_line {n : ℕ} (x y : Eucl n) (i : Fin n) (s : ℝ) :
    ‖x + s • basisVec i - y‖ ^ 2 = ‖x - y‖ ^ 2 + 2 * s * (x - y) i + s ^ 2 := by
  have e : x + s • basisVec i - y = (x - y) + s • basisVec i := by abel
  rw [e, norm_add_sq_real, inner_smul_right, norm_smul]
  have h1 : inner ℝ (x - y) (basisVec i) = (x - y) i := by
    simp [basisVec, EuclideanSpace.inner_single_right]
  have h2 : ‖(basisVec i : Eucl n)‖ = 1 := by simp [basisVec]
  rw [h1, h2, mul_one, Real.norm_eq_abs, sq_abs]
  ring

lemma mollifier (n : ℕ) (η : ℝ) (hη : 0 < η) : ∃ θ : Eucl n → ℝ, ContDiff ℝ ∞ θ ∧ (∀ x, 0 ≤ θ x) ∧
    ∫ x, θ x = 1 ∧ HasCompactSupport θ ∧ ∀ x, θ x ≠ 0 → ‖x‖ < η := by
  let φ : ContDiffBump (0 : Eucl n) := ⟨η / 2, η, by linarith, by linarith⟩
  refine ⟨φ.normed volume, φ.contDiff_normed, φ.nonneg_normed, φ.integral_normed,
    φ.hasCompactSupport_normed, fun x hx => ?_⟩
  have : x ∈ Function.support (φ.normed volume) := hx
  rw [φ.support_normed_eq] at this
  simpa using this

lemma moll_cont {n : ℕ} (B : Set (Eucl n)) (hBm : MeasurableSet B)
    (hBfin : IsFiniteMeasure (volume.restrict B)) (S : Set ℝ) (A : Set (Eucl n))
    (u : ℝ → Eucl n → ℝ) (θ : Eucl n → ℝ) (hθ : Continuous θ) (Cu Cθ : ℝ)
    (hCu : ∀ t ∈ S, ∀ x ∈ B, ‖u t x‖ ≤ Cu) (hCθ : ∀ x, ‖θ x‖ ≤ Cθ)
    (hm : ∀ t ∈ S, ∀ z, AEStronglyMeasurable (fun x => u t x * θ (x - z)) (volume.restrict B))
    (hct : ∀ x ∈ B, ContinuousOn (fun t => u t x) S) :
    ContinuousOn (fun q : ℝ × Eucl n => ∫ x in B, u q.1 x * θ (x - q.2)) (S ×ˢ A) := by
  apply continuousOn_of_dominated (bound := fun _ => Cu * Cθ)
  · intro q hq
    exact hm q.1 hq.1 q.2
  · intro q hq
    filter_upwards [ae_restrict_mem hBm] with x hx
    rw [norm_mul]
    have h1 := hCu q.1 hq.1 x hx
    exact mul_le_mul h1 (hCθ _) (norm_nonneg _) ((norm_nonneg _).trans h1)
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem hBm] with x hx
    apply ContinuousOn.mul
    · exact (hct x hx).comp continuousOn_fst (fun q hq => hq.1)
    · exact (hθ.comp (by fun_prop)).continuousOn

lemma locate (α ε K R R' t0 t1 r u1 : ℝ) (hα : 0 < α) (hε : 0 < ε) (hK0 : 0 ≤ K) (hR : 0 < R)
    (hR1 : R / 2 < R') (hR2 : R' < R) (hK : R ^ 2 ≤ K * t0) (h0 : 0 ≤ t1) (h1 : t1 ≤ t0)
    (hr0 : R / 2 ≤ r) (hu : 0 < u1) (hm : r = R / 2 → ε ≤ u1)
    (hub : u1 < ε * (Real.exp (-α * (r ^ 2 + K * (t0 - t1))) - Real.exp (-α * R' ^ 2))) :
    0 < t1 ∧ r < R' ∧ R / 2 < r := by
  have hKt : 0 ≤ K * (t0 - t1) := mul_nonneg hK0 (by linarith)
  have hEb : Real.exp (-α * R' ^ 2) < Real.exp (-α * (r ^ 2 + K * (t0 - t1))) := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos hε.le (sub_nonpos.mpr (not_lt.mp h))
    linarith
  have hlt : r ^ 2 + K * (t0 - t1) < R' ^ 2 := by
    rw [Real.exp_lt_exp] at hEb
    by_contra h
    have := mul_le_mul_of_nonneg_left (not_lt.mp h) hα.le
    linarith
  have hRR : R' ^ 2 < R ^ 2 := pow_lt_pow_left₀ hR2 (by linarith) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rcases h0.eq_or_lt with h | h
    · exfalso
      rw [← h, sub_zero] at hlt
      linarith [sq_nonneg r]
    · exact h
  · apply lt_of_pow_lt_pow_left₀ 2 (by linarith)
    linarith
  · rcases hr0.eq_or_lt with h | h
    · exfalso
      have h3 := hm h.symm
      have h2 : Real.exp (-α * (r ^ 2 + K * (t0 - t1))) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have := mul_nonneg hα.le (add_nonneg (sq_nonneg r) hKt)
        linarith
      have h4 := Real.exp_pos (-α * R' ^ 2)
      have := mul_le_mul_of_nonneg_left (by linarith : Real.exp (-α * (r ^ 2 + K * (t0 - t1))) -
        Real.exp (-α * R' ^ 2) ≤ 1) hε.le
      linarith
    · exact h

lemma final_arith (S DT g M ε E α K R r n : ℝ) (hS : ε * E * (4 * α ^ 2 * r ^ 2 - 2 * α * n) ≤ S)
    (hDT : DT ≤ ε * (α * K * E)) (hg : g ≤ ε * E) (hT : S - DT - M * g ≤ 0) (hM0 : 0 ≤ M)
    (hbig : M + α * (2 * n + K) < α ^ 2 * R ^ 2) (hε : 0 < ε) (hE : 0 < E) (hR : 0 < R)
    (hr : R / 2 ≤ r) : False := by
  have hMG := mul_le_mul_of_nonneg_left hg hM0
  have hfin : ε * E * (4 * α ^ 2 * r ^ 2 - 2 * α * n - α * K - M) ≤ 0 := by linarith
  have hr3 : (R / 2) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by linarith) hr 2
  have hr4 := mul_le_mul_of_nonneg_left hr3 (sq_nonneg α)
  have : 0 < ε * E * (4 * α ^ 2 * r ^ 2 - 2 * α * n - α * K - M) :=
    mul_pos (mul_pos hε hE) (by linarith)
  linarith

lemma compare {n : ℕ} {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (Ω : Set (Eucl n)) (c : Eucl n → ℝ) (T : ℝ)
    (U : ℝ → LpOn p Ω) (D : ℝ → Fin n → LpOn p Ω) (H : ℝ → Fin n → Fin n → LpOn p Ω)
    (u : ℝ → Eucl n → ℝ) (hΩ : IsOpen Ω) (hU : ContDiffOn ℝ 1 U (Icc 0 T))
    (hW : ∀ t ∈ Icc 0 T, IsW2 Ω (U t) (D t) (H t))
    (hae : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂(volume.restrict Ω), U t x = u t x)
    (hcu : ContinuousOn (fun q : ℝ × Eucl n => u q.1 q.2) (Icc 0 T ×ˢ closure Ω))
    (hin : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂(volume.restrict Ω),
      (∑ i, H t i i x) + c x * u t x - (derivWithin U (Icc 0 T) t : LpOn p Ω) x ≤ 0)
    (hpos : ∀ t ∈ Icc 0 T, ∀ x ∈ Ω, 0 < u t x)
    (y : Eucl n) (R t0 α K ε M R' : ℝ) (ht0 : 0 < t0) (ht0T : t0 ≤ T) (hR : 0 < R)
    (hball : Metric.ball y R ⊆ Ω) (hM : ∀ x ∈ Metric.ball y R, |c x| ≤ M) (hα : 0 < α)
    (hK : R ^ 2 ≤ K * t0) (hK0 : 0 ≤ K) (hM0 : 0 ≤ M)
    (hbig : M + α * (2 * n + K) < α ^ 2 * R ^ 2) (hε : 0 < ε)
    (hm : ∀ t ∈ Icc 0 t0, ∀ x, ‖x - y‖ = R / 2 → ε ≤ u t x) (hR1 : R / 2 < R') (hR2 : R' < R)
    (tb : ℝ) (xb : Eucl n) (htb : tb ∈ Icc 0 t0) (hxb : R / 2 ≤ ‖xb - y‖) (hxb' : ‖xb - y‖ ≤ R') :
    ε * (Real.exp (-α * (‖xb - y‖ ^ 2 + K * (t0 - tb))) - Real.exp (-α * R' ^ 2)) ≤ u tb xb := by
  by_contra hcon
  have hcon := not_le.mp hcon
  obtain ⟨b, hb⟩ : ∃ b, b = Real.exp (-α * R' ^ 2) := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; positivity
  rw [← hb] at hcon
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = ε * (Real.exp (-α * (‖xb - y‖ ^ 2 + K * (t0 - tb))) - b) - u tb xb :=
    ⟨_, rfl⟩
  have hμ0 : 0 < μ := by rw [hμ]; linarith
  have hsubT : ∀ t ∈ Icc 0 t0, t ∈ Icc 0 T := fun t h => ⟨h.1, h.2.trans ht0T⟩
  have hcb : Metric.closedBall y R ⊆ closure Ω := by
    rw [← closure_ball y hR.ne']; exact closure_mono hball
  have hKc : IsCompact (Icc 0 T ×ˢ Metric.closedBall y R) :=
    isCompact_Icc.prod (isCompact_closedBall y R)
  have hcu' := hcu.mono (prod_mono_right hcb : Icc 0 T ×ˢ Metric.closedBall y R ⊆ _)
  have huc := hKc.uniformContinuousOn_of_continuous hcu'
  obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuousOn_iff.mp huc (μ / 4) (by linarith)
  obtain ⟨Cu, hCu⟩ := hKc.exists_bound_of_continuousOn hcu'
  obtain ⟨η, hη0, hη1, hη2⟩ : ∃ η, 0 < η ∧ η < δ ∧ η < R - R' :=
    ⟨min δ (R - R') / 2, by have := lt_min hδ (sub_pos.mpr hR2); linarith,
      by have := lt_min hδ (sub_pos.mpr hR2); have := min_le_left δ (R - R'); linarith,
      by have := lt_min hδ (sub_pos.mpr hR2); have := min_le_right δ (R - R'); linarith⟩
  obtain ⟨θ, hθs, hθ0, hθ1, hθc, hθt⟩ := mollifier n η hη0
  obtain ⟨Cθ, hCθ⟩ := hθs.continuous.bounded_above_of_compact_support hθc
  obtain ⟨B, hBdef⟩ : ∃ B, B = Metric.ball y R := ⟨_, rfl⟩
  have hBm : MeasurableSet B := by rw [hBdef]; exact measurableSet_ball
  have hBfin : IsFiniteMeasure (volume.restrict B) :=
    ⟨by rw [hBdef]; simpa using measure_ball_lt_top⟩
  have hBc : B ⊆ Metric.closedBall y R := by rw [hBdef]; exact Metric.ball_subset_closedBall
  have hBΩ : B ⊆ Ω := by rw [hBdef]; exact hball
  -- the test functions
  have ψs : ∀ z : Eucl n, ContDiff ℝ ∞ (fun x => θ (x - z)) := fun z =>
    hθs.comp (contDiff_id.sub contDiff_const)
  have ψt : ∀ z : Eucl n, tsupport (fun x => θ (x - z)) ⊆ Metric.closedBall z η := by
    intro z
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (hθt _ hx).le
  have ψc : ∀ z : Eucl n, HasCompactSupport (fun x => θ (x - z)) := fun z =>
    (isCompact_closedBall z η).of_isClosed_subset (isClosed_tsupport _) (ψt z)
  have ψB : ∀ z : Eucl n, ‖z - y‖ ≤ R' → tsupport (fun x => θ (x - z)) ⊆ B := by
    intro z hz x hx
    have h1 := ψt z hx
    rw [Metric.mem_closedBall, dist_eq_norm] at h1
    rw [hBdef, Metric.mem_ball, dist_eq_norm]
    have := norm_sub_le_norm_sub_add_norm_sub x z y
    linarith
  have umeas : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (u t) (volume.restrict B) := by
    intro t ht
    apply ContinuousOn.aestronglyMeasurable _ hBm
    have : ContinuousOn (fun x : Eucl n => (t, x)) B := by fun_prop
    exact hcu'.comp this (fun x hx => ⟨ht, hBc hx⟩)
  have uint : ∀ t ∈ Icc 0 T, Integrable (u t) (volume.restrict B) := by
    intro t ht
    apply (integrable_const Cu).mono' (umeas t ht)
    filter_upwards [ae_restrict_mem hBm] with x hx
    exact hCu (t, x) ⟨ht, hBc hx⟩
  have uθint : ∀ t ∈ Icc 0 T, ∀ z, Integrable (fun x => u t x * θ (x - z)) (volume.restrict B) := by
    intro t ht z
    apply ((uint t ht).norm.mul_const Cθ).mono'
      ((umeas t ht).mul (ψs z).continuous.aestronglyMeasurable)
    filter_upwards with x
    change ‖u t x * θ (x - z)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hCθ _) (norm_nonneg _)
  obtain ⟨G, hG⟩ : ∃ G : ℝ → Eucl n → ℝ, G = fun t z => ∫ x in B, u t x * θ (x - z) := ⟨_, rfl⟩
  have happ : ∀ t ∈ Icc 0 t0, ∀ z, ‖z - y‖ ≤ R' → |G t z - u t z| ≤ μ / 4 := by
    intro t ht z hz
    rw [hG]
    apply ball_approx B hBm (u t) (fun x => θ (x - z)) z (μ / 4) (ψs z).continuous (ψc z) _
      (fun x => hθ0 _) _ (uθint t (hsubT t ht) z)
    · intro x hx hne
      have h1 := hθt _ hne
      have hzB : z ∈ Metric.closedBall y R := by
        rw [Metric.mem_closedBall, dist_eq_norm]; linarith
      have := hδu (t, x) ⟨hsubT t ht, hBc hx⟩ (t, z) ⟨hsubT t ht, hzB⟩ (by
        rw [Prod.dist_eq]
        simp only [dist_self]
        rw [max_eq_right dist_nonneg, dist_eq_norm]; linarith)
      rw [Real.dist_eq] at this
      exact this.le
    · intro x hx
      exact image_eq_zero_of_notMem_tsupport (f := fun x => θ (x - z)) fun h => hx (ψB z hz h)
    · rw [integral_sub_right_eq_self θ z, hθ1]
  obtain ⟨A, hA⟩ : ∃ A : Set (Eucl n), A = {x | R / 2 ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ R'} := ⟨_, rfl⟩
  have hAc : IsCompact A := by
    apply (isCompact_closedBall y R').of_isClosed_subset
    · rw [hA]
      have hcn : Continuous (fun x : Eucl n => ‖x - y‖) := by fun_prop
      exact (isClosed_le continuous_const hcn).inter (isClosed_le hcn continuous_const)
    · intro x hx
      rw [hA] at hx
      rw [Metric.mem_closedBall, dist_eq_norm]; exact hx.2
  have hGc : ContinuousOn (fun q : ℝ × Eucl n => G q.1 q.2) (Icc 0 t0 ×ˢ A) := by
    rw [hG]
    refine moll_cont B hBm hBfin (Icc 0 t0) A u θ hθs.continuous Cu Cθ
      (fun t ht x hx => hCu (t, x) ⟨hsubT t ht, hBc hx⟩) hCθ
      (fun t ht z => (uθint t (hsubT t ht) z).aestronglyMeasurable) (fun x hx => ?_)
    have : ContinuousOn (fun t : ℝ => (t, x)) (Icc 0 t0) := by fun_prop
    exact hcu'.comp this (fun t ht => ⟨hsubT t ht, hBc hx⟩)
  obtain ⟨w, hw⟩ : ∃ w : ℝ × Eucl n → ℝ, w = fun q => G q.1 q.2 -
    ε * (Real.exp (-α * (‖q.2 - y‖ ^ 2 + K * (t0 - q.1))) - b) := ⟨_, rfl⟩
  have hwc : ContinuousOn w (Icc 0 t0 ×ˢ A) := by
    rw [hw]
    apply hGc.sub
    apply Continuous.continuousOn
    fun_prop
  have hbmem : (tb, xb) ∈ Icc 0 t0 ×ˢ A := ⟨htb, by rw [hA]; exact ⟨hxb, hxb'⟩⟩
  obtain ⟨⟨t1, x1⟩, hq1, hmin⟩ := (isCompact_Icc.prod hAc).exists_isMinOn ⟨_, hbmem⟩ hwc
  have hx1 : R / 2 ≤ ‖x1 - y‖ ∧ ‖x1 - y‖ ≤ R' := by have := hq1.2; rw [hA] at this; exact this
  have ht1 : t1 ∈ Icc 0 t0 := hq1.1
  have hx1Ω : x1 ∈ Ω := hball (by rw [Metric.mem_ball, dist_eq_norm]; linarith)
  have hneg : w (t1, x1) ≤ -(3 * μ / 4) := by
    have h1 := isMinOn_iff.mp hmin _ hbmem
    have h2 := abs_le.mp (happ tb htb xb hxb')
    have h3 : w (tb, xb) = G tb xb - (μ + u tb xb) := by rw [hw, hμ]; ring
    linarith [h2.2]
  have hge : u t1 x1 - μ / 4 ≤ G t1 x1 := by
    have h2 := abs_le.mp (happ t1 ht1 x1 hx1.2)
    linarith [h2.1]
  have hu1 : 0 < u t1 x1 := hpos t1 (hsubT _ ht1) x1 hx1Ω
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-α * (‖x1 - y‖ ^ 2 + K * (t0 - t1))) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; positivity
  have hw1 : w (t1, x1) = G t1 x1 - ε * (E - b) := by rw [hw, hE]
  have hub : u t1 x1 < ε * (E - b) := by linarith
  obtain ⟨ht1pos, hrR', hr2⟩ := locate α ε K R R' t0 t1 ‖x1 - y‖ (u t1 x1) hα hε hK0 hR hR1 hR2 hK
    ht1.1 ht1.2 hx1.1 hu1 (hm t1 ht1 x1) (by rw [← hE, ← hb]; exact hub)
  -- time derivative
  obtain ⟨V, hV⟩ : ∃ V : LpOn p Ω, V = derivWithin U (Icc 0 T) t1 := ⟨_, rfl⟩
  have htime : (∫ x in Ω, V x * θ (x - x1)) ≤ ε * (α * K * E) := by
    obtain ⟨L, hL⟩ := functional p Ω (fun x => θ (x - x1)) (ψs x1) (ψc x1)
    have h1 : HasDerivWithinAt U V (Icc 0 T) t1 := by
      rw [hV]
      exact ((hU.differentiableOn (by simp)) t1 (hsubT _ ht1)).hasDerivWithinAt
    have h2 : HasDerivWithinAt (fun t => L (U t)) (L V) (Icc 0 T) t1 :=
      L.hasFDerivAt.comp_hasDerivWithinAt t1 h1
    have hsub : Icc 0 t1 ⊆ Icc 0 T := Icc_subset_Icc_right (ht1.2.trans ht0T)
    have h3 : HasDerivWithinAt (fun t => G t x1) (L V) (Icc 0 t1) t1 := by
      apply (h2.mono hsub).congr_of_mem _ (right_mem_Icc.mpr ht1pos.le)
      intro t ht
      rw [hL, hG]
      exact to_ball Ω B hΩ hBΩ (U t) (u t) (hae t (hsub ht)) _ (ψB x1 hx1.2)
    have h6 : IsMinOn (fun t => G t x1 - ε * (Real.exp (-α * (‖x1 - y‖ ^ 2 + K * (t0 - t))) - b))
        (Icc 0 t1) t1 := by
      rw [isMinOn_iff]
      intro t ht
      have := isMinOn_iff.mp hmin (t, x1) ⟨⟨ht.1, ht.2.trans ht1.2⟩, hq1.2⟩
      rw [hw] at this
      exact this
    rw [← hL V, hE]
    exact time_min _ _ _ _ _ _ _ _ _ h3 ht1pos h6
  -- space derivatives
  have hspace : ∀ i : Fin n, ε * (E * (4 * α ^ 2 * ((x1 - y) i) ^ 2 - 2 * α)) ≤
      ∫ x in B, u t1 x * fderiv ℝ (fun z => fderiv ℝ (fun x => θ (x - x1)) z (basisVec i)) x
        (basisVec i) := by
    intro i
    obtain ⟨κ, hκ⟩ : ∃ κ, κ = Real.exp (-α * (K * (t0 - t1))) := ⟨_, rfl⟩
    have hEκ : E = Real.exp (-α * ‖x1 - y‖ ^ 2) * κ := by
      rw [hE, hκ, ← Real.exp_add]; ring_nf
    have hi := uint t1 (hsubT _ ht1)
    have hline : (fun s : ℝ => w (t1, x1 + s • basisVec i)) = (fun s : ℝ =>
        (∫ x in B, u t1 x * θ (x - s • basisVec i - x1)) - ε * (Real.exp
          (-α * (‖x1 - y‖ ^ 2 + 2 * s * (x1 - y) i + s ^ 2)) * κ - b)) := by
      funext s
      rw [hw, hG]
      simp only
      rw [norm_line, hκ, ← Real.exp_add]
      congr 1
      · congr 1
        funext x
        congr 2
        abel
      · ring_nf
    have hlm : IsLocalMin (fun s : ℝ => w (t1, x1 + s • basisVec i)) 0 := by
      have hct : Continuous (fun s : ℝ => ‖x1 + s • basisVec i - y‖) := by fun_prop
      have e1 := hct.continuousAt.eventually_mem (x := 0)
        (Ioo_mem_nhds (a := R / 2) (b := R') (by simpa using hr2) (by simpa using hrR'))
      filter_upwards [e1] with s hs
      have := isMinOn_iff.mp hmin (t1, x1 + s • basisVec i)
        ⟨ht1, by rw [hA]; exact ⟨hs.1.le, hs.2.le⟩⟩
      simpa using this
    rw [hline] at hlm
    rw [hEκ]
    exact space_min (volume.restrict B) (u t1) hi (fun x => θ (x - x1)) (ψs x1) (ψc x1)
      (basisVec i) α _ _ κ ε b hlm
  have hsum : ∑ i, ((x1 - y) i) ^ 2 = ‖x1 - y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp
  have hS := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hspace i
  have hS' : ∑ i : Fin n, ε * (E * (4 * α ^ 2 * ((x1 - y) i) ^ 2 - 2 * α)) =
      ε * E * (4 * α ^ 2 * ‖x1 - y‖ ^ 2 - 2 * α * n) := by
    rw [← hsum]
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hS'] at hS
  have hT := test_ineq Ω B hΩ hBΩ c M (by rw [hBdef]; exact hM) (U t1) V (D t1) (H t1) (u t1)
    (hW t1 (hsubT _ ht1)) (hae t1 (hsubT _ ht1)) (by rw [hV]; exact hin t1 (hsubT _ ht1))
    (hpos t1 (hsubT _ ht1)) (fun x => θ (x - x1)) (ψs x1) (ψc x1) (ψB x1 hx1.2) (fun x => hθ0 _)
  have hGle : (∫ x in B, u t1 x * θ (x - x1)) ≤ ε * E := by
    have h1 : G t1 x1 = ∫ x in B, u t1 x * θ (x - x1) := by rw [hG]
    have h2 : ε * (E - b) ≤ ε * E := mul_le_mul_of_nonneg_left (by linarith) hε.le
    rw [← h1]; linarith
  exact final_arith _ _ _ M ε E α K R ‖x1 - y‖ n hS htime hGle hT hM0 hbig hε hE0 hR hx1.1

lemma interior_ball {n : ℕ} (Ω : Set (Eucl n)) (x0 : Eucl n) (ρ : Eucl n → ℝ)
    (h : IsDefiningAt Ω x0 ρ) (ν : Eucl n) (hν : ν = ‖gradient ρ x0‖⁻¹ • gradient ρ x0) :
    ‖ν‖ = 1 ∧ ∃ R, 0 < R ∧ Metric.ball (x0 + R • ν) R ⊆ Ω := by
  have hg : 0 < ‖gradient ρ x0‖ := norm_pos_iff.mpr h.gradient_ne
  have hν1 : ‖ν‖ = 1 := by
    rw [hν, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hg.ne']
  refine ⟨hν1, ?_⟩
  have hdρ : ∀ d, fderiv ℝ ρ x0 d = ‖gradient ρ x0‖ * inner ℝ ν d := by
    intro d
    rw [hν, real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hg.ne', one_mul, gradient,
      InnerProductSpace.toDual_symm_apply]
  have hsm : ContDiff ℝ 1 (fderiv ℝ ρ) := h.smooth.fderiv_right (by norm_cast)
  obtain ⟨C, s, hs, hL⟩ := hsm.contDiffAt (x := x0).exists_lipschitzOnWith
  obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hs h.local_eq)
  have hC : (0:ℝ) ≤ C := C.2
  obtain ⟨R, hR0, hR1, hR2⟩ : ∃ R, 0 < R ∧ 2 * R ≤ δ ∧ (C + 1) * (2 * R) ≤ ‖gradient ρ x0‖ := by
    refine ⟨min (δ / 2) (‖gradient ρ x0‖ / (2 * (C + 1))), by positivity, ?_, ?_⟩
    · linarith [min_le_left (δ / 2) (‖gradient ρ x0‖ / (2 * (C + 1)))]
    · have := min_le_right (δ / 2) (‖gradient ρ x0‖ / (2 * (C + 1)))
      rw [le_div_iff₀ (by positivity)] at this
      linarith
  refine ⟨R, hR0, fun x hx => ?_⟩
  obtain ⟨d, hd⟩ : ∃ d, d = x - x0 := ⟨_, rfl⟩
  have hx1 : ‖d - R • ν‖ < R := by
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have e : x - x0 - R • ν = x - (x0 + R • ν) := by abel
    rw [hd, e]; exact hx
  have hd2 : ‖d‖ < 2 * R := by
    have h1 := norm_sub_norm_le d (R • ν)
    rw [norm_smul, hν1, Real.norm_eq_abs, abs_of_pos hR0] at h1
    linarith
  have hd3 : ‖d‖ ^ 2 < 2 * R * inner ℝ ν d := by
    have h1 : ‖d - R • ν‖ ^ 2 < R ^ 2 := by
      apply pow_lt_pow_left₀ hx1 (norm_nonneg _) (by norm_num)
    rw [norm_sub_sq_real, norm_smul, hν1, Real.norm_eq_abs, abs_of_pos hR0, inner_smul_right,
      real_inner_comm] at h1
    linarith
  have hsub : Metric.closedBall x0 ‖d‖ ⊆ Metric.ball x0 δ :=
    Metric.closedBall_subset_ball (by linarith)
  have hmv := (convex_closedBall x0 ‖d‖).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (f := ρ)
    (φ := fderiv ℝ ρ x0) (C := C * ‖d‖) (x := x0) (y := x)
    (fun z _ => (h.smooth.differentiable (by simp)) z)
    (fun z hz => by
      have h1 := hL.dist_le_mul z (hδs (hsub hz)).1 x0 (hδs (Metric.mem_ball_self hδ)).1
      rw [dist_eq_norm] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hz hC))
    (Metric.mem_closedBall_self (norm_nonneg _))
    (by rw [Metric.mem_closedBall, dist_eq_norm, hd])
  rw [h.zero, ← hd, hdρ, Real.norm_eq_abs] at hmv
  have h2 := (abs_le.mp hmv).1
  have hxδ : x ∈ Metric.ball x0 δ := hsub (by rw [Metric.mem_closedBall, dist_eq_norm, hd])
  apply ((hδs hxδ).2 : x ∈ Ω ↔ 0 < ρ x).mpr
  have hin : 0 < inner ℝ ν d := by
    by_contra hh
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 2 * R) (not_lt.mp hh)
    nlinarith [sq_nonneg ‖d‖]
  have h3 := mul_le_mul_of_nonneg_left hd3.le hC
  have h4 := mul_le_mul_of_nonneg_right hR2 hin.le
  have h5 := mul_pos hR0 hin
  nlinarith

theorem parabolic : ParabolicHopf := by
  intro n p _ Ω c T U D H u du _ hΩ _ hc hT hU _ _ hW hrep hcu _ hin hpos t0 ht0 x0 hx0 ν hν
  obtain ⟨ρ, hρ, hνe⟩ := hν
  obtain ⟨hν1, R, hR, hball⟩ := interior_ball Ω x0 ρ hρ ν hνe
  obtain ⟨y, hy⟩ : ∃ y, y = x0 + R • ν := ⟨_, rfl⟩
  rw [← hy] at hball
  have ht0' : t0 ∈ Icc 0 T := ⟨ht0.1.le, ht0.2⟩
  have hcb : Metric.closedBall y R ⊆ closure Ω := by
    rw [← closure_ball y hR.ne']; exact closure_mono hball
  obtain ⟨M1, hM1⟩ := (isCompact_closedBall y R).exists_bound_of_continuousOn (hc.mono hcb)
  obtain ⟨M, hM0, hM⟩ : ∃ M, 0 ≤ M ∧ ∀ x ∈ Metric.ball y R, |c x| ≤ M :=
    ⟨max M1 0, le_max_right _ _, fun x hx =>
      (hM1 x (Metric.ball_subset_closedBall hx)).trans (le_max_left _ _)⟩
  have hhalf : Metric.closedBall y (R / 2) ⊆ Ω :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨ε, hε, hm⟩ : ∃ ε, 0 < ε ∧ ∀ t ∈ Icc 0 t0, ∀ x, ‖x - y‖ = R / 2 → ε ≤ u t x := by
    have hsub : Icc 0 t0 ×ˢ Metric.closedBall y (R / 2) ⊆ Icc 0 T ×ˢ closure Ω :=
      prod_mono (Icc_subset_Icc_right ht0.2) (hhalf.trans subset_closure)
    obtain ⟨q, hq, hqm⟩ := (isCompact_Icc.prod (isCompact_closedBall y (R / 2))).exists_isMinOn
      ⟨(t0, y), ⟨right_mem_Icc.mpr ht0.1.le, Metric.mem_closedBall_self (by linarith)⟩⟩
      (hcu.mono hsub)
    refine ⟨u q.1 q.2, hpos _ (hsub hq).1 _ (hhalf hq.2), fun t ht x hx => ?_⟩
    exact isMinOn_iff.mp hqm (t, x) ⟨ht, by rw [Metric.mem_closedBall, dist_eq_norm, hx]⟩
  obtain ⟨K, hK0, hK⟩ : ∃ K, 0 ≤ K ∧ R ^ 2 ≤ K * t0 :=
    ⟨R ^ 2 / t0, div_nonneg (sq_nonneg _) ht0.1.le, by rw [div_mul_cancel₀ _ ht0.1.ne']⟩
  obtain ⟨α, hα, hbig⟩ : ∃ α, 0 < α ∧ M + α * (2 * n + K) < α ^ 2 * R ^ 2 := by
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have h0 : 0 ≤ (M + 2 * n + K + 1) / R ^ 2 := by positivity
    refine ⟨(M + 2 * n + K + 1) / R ^ 2 + 1, by linarith, ?_⟩
    obtain ⟨a, ha⟩ : ∃ a, a = (M + 2 * n + K + 1) / R ^ 2 + 1 := ⟨_, rfl⟩
    have h1 : a * R ^ 2 = M + 2 * n + K + 1 + R ^ 2 := by
      rw [ha, add_mul, div_mul_cancel₀ _ (by positivity)]; ring
    have h2 : 1 ≤ a := by linarith
    rw [← ha, pow_two a, mul_assoc, h1]
    have h3 : M ≤ a * M := le_mul_of_one_le_left hM0 h2
    have h4 : 0 < a * (1 + R ^ 2) := by positivity
    linarith
  have hlow : ∀ x, R / 2 ≤ ‖x - y‖ → ‖x - y‖ < R →
      ε * (Real.exp (-α * ‖x - y‖ ^ 2) - Real.exp (-α * R ^ 2)) ≤ u t0 x := by
    intro x h1 h2
    have hct : Continuous (fun r : ℝ =>
      ε * (Real.exp (-α * ‖x - y‖ ^ 2) - Real.exp (-α * r ^ 2))) := by fun_prop
    apply le_of_tendsto (hct.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio R)))
    filter_upwards [Ioo_mem_nhdsLT h2] with r hr
    have := compare Ω c T U D H u hΩ hU hW (fun t ht => (hrep t ht).ae_eq) hcu hin hpos y R t0 α K
      ε M r ht0.1 ht0.2 hR hball hM hα hK hK0 hM0 hbig hε hm (h1.trans_lt hr.1) hr.2 t0 x
      (right_mem_Icc.mpr ht0.1.le) h1 hr.1.le
    simpa using this
  have hx0c : x0 ∈ closure Ω := frontier_subset_closure hx0
  have hnorm : ∀ s ∈ Icc 0 (R / 2), ‖x0 + s • ν - y‖ = R - s := by
    intro s hs
    have e : x0 + s • ν - y = (s - R) • ν := by rw [hy, sub_smul]; abel
    rw [e, norm_smul, hν1, mul_one, Real.norm_eq_abs, abs_of_nonpos (by linarith [hs.2])]
    ring
  have hmaps : MapsTo (fun s : ℝ => x0 + s • ν) (Icc 0 (R / 2)) (closure Ω) := by
    intro s hs
    apply hcb
    rw [Metric.mem_closedBall, dist_eq_norm, hnorm s hs]
    linarith [hs.1]
  have d1 : HasDerivWithinAt (fun s : ℝ => x0 + s • ν) ν (Icc 0 (R / 2)) 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const ν).const_add x0).hasDerivWithinAt
  have d2 : HasDerivWithinAt (fun s : ℝ => u t0 (x0 + s • ν)) (du t0 x0 ν) (Icc 0 (R / 2)) 0 := by
    have h1 : HasFDerivWithinAt (u t0) (du t0 x0) (closure Ω) (x0 + (0:ℝ) • ν) := by
      simpa using (hrep t0 ht0').hasDeriv x0 hx0c
    exact h1.comp_hasDerivWithinAt 0 d1 hmaps
  have d3 : HasDerivAt (fun s : ℝ => ε * (Real.exp (-α * (R - s) ^ 2) - Real.exp (-α * R ^ 2)))
      (ε * (2 * α * R * Real.exp (-α * R ^ 2))) 0 := by
    have hq : HasDerivAt (fun s : ℝ => (R - s) ^ 2) (-(2 * R)) 0 :=
      (((hasDerivAt_id' (0:ℝ)).const_sub R).pow 2).congr_deriv (by norm_num)
    refine (((hq.const_mul (-α)).exp.sub_const (Real.exp (-α * R ^ 2))).const_mul ε).congr_deriv ?_
    rw [sub_zero]
    ring
  have d4 := d2.sub d3.hasDerivWithinAt
  have hmin : IsMinOn (fun s : ℝ => u t0 (x0 + s • ν) -
      ε * (Real.exp (-α * (R - s) ^ 2) - Real.exp (-α * R ^ 2))) (Icc 0 (R / 2)) 0 := by
    rw [isMinOn_iff]
    intro s hs
    have h0 : u t0 (x0 + (0:ℝ) • ν) = 0 := by
      rw [zero_smul, add_zero]; exact (hrep t0 ht0').boundary x0 hx0
    simp only [h0, sub_zero, sub_self, mul_zero]
    rcases hs.1.eq_or_lt with h | h
    · rw [← h, h0]; simp
    · have h1 := hlow (x0 + s • ν) (by rw [hnorm s hs]; linarith [hs.2])
        (by rw [hnorm s hs]; linarith)
      rw [hnorm s hs] at h1
      linarith
  have hcone : (R / 2) - (0:ℝ) ∈ posTangentConeAt (Icc 0 (R / 2)) 0 :=
    sub_mem_posTangentConeAt_of_segment_subset (by rw [segment_eq_Icc (by linarith)])
  have h9 := hmin.localize.hasFDerivWithinAt_nonneg d4.hasFDerivWithinAt hcone
  simp at h9
  have h10 : 0 < ε * (2 * α * R * Real.exp (-α * R ^ 2)) := by positivity
  simp only [neg_mul] at h10
  by_contra hh
  have h11 := not_lt.mp hh
  nlinarith

theorem elliptic : EllipticHopf := by
  intro n p _ Ω c U D H u du hp hΩ hb hc hW hrep hin hpos x0 hx0 ν hν
  refine parabolic n p Ω c 1 (fun _ => U) (fun _ => D) (fun _ => H) (fun _ => u) (fun _ => du)
    hp hΩ hb hc one_pos contDiffOn_const (fun _ => continuousOn_const)
    (fun _ _ => continuousOn_const) (fun _ _ => hW) (fun _ _ => hrep) ?_ ?_ ?_ (fun _ _ => hpos)
    1 ⟨one_pos, le_rfl⟩ x0 hx0 ν hν
  · have h : ContinuousOn u (closure Ω) := fun x hx => (hrep.hasDeriv x hx).continuousWithinAt
    exact h.comp continuousOn_snd (fun q hq => hq.2)
  · exact hrep.deriv_cont.comp continuousOn_snd (fun q hq => hq.2)
  · intro t _
    have e : derivWithin (fun _ : ℝ => U) (Icc 0 1) t = 0 := by simp
    rw [e]
    filter_upwards [hin, Lp.coeFn_zero ℝ p (volume.restrict Ω)] with x h1 h2
    rw [h2]
    simpa using h1

end OMA.P163495

theorem OMA.solution : type_of% @OMA.S_mo_163495.main := by
  exact ⟨OMA.P163495.elliptic, OMA.P163495.parabolic⟩
