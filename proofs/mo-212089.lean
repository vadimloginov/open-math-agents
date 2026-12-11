import OMAStatements.S_mo_212089
import Mathlib

-- Problem: mo-212089
-- Upstream: https://mathoverflow.net/questions/212089
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_212089

open OMA.S_mo_212089

private theorem fpos (m : ℕ) {a : ℝ} (ha : 0 < a) (s : ℝ) :
    0 < calabiF' m a s ∧ 0 < calabiF'' m a s := by
  constructor
  · unfold calabiF'
    positivity
  · unfold calabiF''
    positivity

private theorem fderiv (m : ℕ) {a : ℝ} (ha : 0 < a) (s : ℝ) :
    HasDerivAt (calabiF' m a) (calabiF'' m a s) s := by
  have hx : 0 < a + Real.exp s := by positivity
  have hk : 0 < (m : ℝ) + 1 := by positivity
  have hexp : 1 / ((m : ℝ) + 1) - 1 = -((m : ℝ) / ((m : ℝ) + 1)) := by
    field_simp
    ring
  have h := (Real.hasDerivAt_rpow_const
    (p := 1 / ((m : ℝ) + 1)) (Or.inl hx.ne')).comp s
    ((Real.hasDerivAt_exp s).const_add a)
  rw [hexp, Real.rpow_neg hx.le] at h
  have heq : calabiF'' m a s =
      (1 / ((m : ℝ) + 1) * ((a + Real.exp s) ^ ((m : ℝ) / ((m : ℝ) + 1)))⁻¹) *
        Real.exp s := by
    unfold calabiF''
    rw [div_eq_mul_inv (Real.exp s), mul_inv]
    ring
  rw [heq]
  exact h

private theorem fprod (m : ℕ) {a : ℝ} (ha : 0 < a) (s : ℝ) :
    (calabiF' m a s) ^ m * calabiF'' m a s = Real.exp s / ((m : ℝ) + 1) := by
  have hx : 0 < a + Real.exp s := by positivity
  have hk : 0 < (m : ℝ) + 1 := by positivity
  have he : (1 / ((m : ℝ) + 1)) * (m : ℝ) = (m : ℝ) / ((m : ℝ) + 1) := by ring
  unfold calabiF' calabiF''
  rw [← Real.rpow_mul_natCast hx.le, he]
  field_simp [(Real.rpow_pos_of_pos hx _).ne']

private theorem radial (m : ℕ) {a : ℝ} (ha : 0 < a) (M : ℝ) :
    ∃ S : ℝ, 0 < S ∧ M < ∫ s in (0 : ℝ)..S, Real.sqrt (calabiF'' m a s) := by
  let k : ℝ := (m : ℝ) + 1
  have hk : 0 < k := by dsimp [k]; positivity
  let c : ℝ := Real.sqrt (1 / (k * (a + 1)))
  have hc : 0 < c := by dsimp [c]; positivity
  let S : ℝ := (|M| + 1) / c
  have hS : 0 < S := by dsimp [S]; positivity
  refine ⟨S, hS, ?_⟩
  have hcont : Continuous fun s : ℝ => Real.sqrt (calabiF'' m a s) := by
    apply Continuous.sqrt
    unfold calabiF''
    apply Real.continuous_exp.div
    · exact continuous_const.mul
        ((continuous_const.add Real.continuous_exp).rpow_const (fun _ => Or.inr (by positivity)))
    · intro s
      positivity
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) S, c ≤ Real.sqrt (calabiF'' m a s) := by
    intro s hs
    have hexp : 1 ≤ Real.exp s := Real.one_le_exp_iff.mpr hs.1
    have hbase : 1 ≤ a + Real.exp s := by linarith
    have hpow : (a + Real.exp s) ^ ((m : ℝ) / k) ≤ a + Real.exp s := by
      have hp : (m : ℝ) / k ≤ 1 := (div_le_one hk).mpr (by dsimp [k]; linarith)
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hbase hp
    have hsum : a + Real.exp s ≤ (a + 1) * Real.exp s := by nlinarith
    apply Real.sqrt_le_sqrt
    change 1 / (k * (a + 1)) ≤ Real.exp s / (k * (a + Real.exp s) ^ ((m : ℝ) / k))
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      (mul_le_mul_of_nonneg_left (hpow.trans hsum) hk.le)
  have hi := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hS.le
    (continuous_const.intervalIntegrable (0 : ℝ) S) (hcont.intervalIntegrable 0 S) hbound
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hi
  have hSc : S * c = |M| + 1 := div_mul_cancel₀ _ hc.ne'
  rw [hSc] at hi
  linarith [le_abs_self M]

private theorem isODE (m : ℕ) {a : ℝ} (ha : 0 < a) :
    (∀ s : ℝ, 0 < calabiF' m a s ∧ 0 < calabiF'' m a s) ∧
    (∀ s : ℝ, HasDerivAt (calabiF' m a) (calabiF'' m a s) s) ∧
    (∀ s : ℝ, (calabiF' m a s) ^ m * calabiF'' m a s * Real.exp (-s) =
      1 / ((m : ℝ) + 1)) ∧
    (∀ M : ℝ, ∃ S : ℝ, 0 < S ∧ M < ∫ s in (0 : ℝ)..S, Real.sqrt (calabiF'' m a s)) := by
  refine ⟨fpos m ha, fderiv m ha, ?_, radial m ha⟩
  intro s
  rw [fprod m ha, Real.exp_neg]
  field_simp [(Real.exp_pos s).ne']

private noncomputable def extendMetric (b c d e : ℂ) (t : ℝ) (u : Fin 3 → ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j =>
    (!![b, c, 0; d, e, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℂ) i j +
      (t : ℂ) * u i * star (u j)

private theorem normSq_star_mul (z : ℂ) : (Complex.normSq z : ℂ) = star z * z :=
  Complex.normSq_eq_conj_mul_self

private theorem extend_det (b c d e : ℂ) (t : ℝ) (u : Fin 3 → ℂ) :
    (extendMetric b c d e t u).det = (b * e - c * d) * (t : ℂ) * (Complex.normSq (u 2) : ℂ) := by
  simp [Matrix.det_fin_three, extendMetric, normSq_star_mul]
  ring

private theorem extend_hermitian (b c d e : ℂ) (t : ℝ) (u : Fin 3 → ℂ)
    (hb : star b = b) (he : star e = e) (hc : star c = d) :
    ∀ i j : Fin 3, star (extendMetric b c d e t u i j) = extendMetric b c d e t u j i := by
  have hd : star d = c := by rw [← hc, star_star]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [extendMetric, star_add, star_mul, hb, he, hc, hd] <;> ring

private theorem extend_quad (b c d e : ℂ) (t : ℝ) (u v : Fin 3 → ℂ) :
    (∑ i : Fin 3, ∑ j : Fin 3, star (v i) * extendMetric b c d e t u i j * v j).re =
      (star (v 0) * b * v 0 + star (v 0) * c * v 1 +
        star (v 1) * d * v 0 + star (v 1) * e * v 1).re +
      t * Complex.normSq (star (u 0) * v 0 + star (u 1) * v 1 + star (u 2) * v 2) := by
  rw [← Complex.ofReal_re (t * _), ← Complex.add_re, Complex.ofReal_mul, normSq_star_mul]
  congr 1
  simp [extendMetric, Fin.sum_univ_succ, star_add, star_mul, Fin.succ_zero_eq_one]
  ring

private theorem extend_pos (b c d e : ℂ) {t : ℝ} (ht : 0 < t) (u : Fin 3 → ℂ)
    (hu : u 2 ≠ 0)
    (hbase : ∀ x y : ℂ, x ≠ 0 ∨ y ≠ 0 →
      0 < (star x * b * x + star x * c * y + star y * d * x + star y * e * y).re)
    (v : Fin 3 → ℂ) (hv : v ≠ 0) :
    0 < (∑ i : Fin 3, ∑ j : Fin 3, star (v i) * extendMetric b c d e t u i j * v j).re := by
  rw [extend_quad]
  by_cases h : v 0 ≠ 0 ∨ v 1 ≠ 0
  · have hn := Complex.normSq_nonneg (star (u 0) * v 0 + star (u 1) * v 1 + star (u 2) * v 2)
    exact add_pos_of_pos_of_nonneg (hbase _ _ h) (mul_nonneg ht.le hn)
  · push Not at h
    obtain ⟨h0, h1⟩ := h
    have h2 : v 2 ≠ 0 := by
      intro hz
      apply hv
      funext i
      fin_cases i
      · exact h0
      · exact h1
      · exact hz
    have hs : star (u 2) ≠ 0 := by simpa using hu
    simpa [h0, h1] using mul_pos ht (Complex.normSq_pos.mpr (mul_ne_zero hs h2))

private theorem cp2_base_positive (z₁ z₂ : ℂ) {r : ℝ} (hr : 0 < r)
    (x y : ℂ) (hxy : x ≠ 0 ∨ y ≠ 0) :
    let ρ : ℝ := 1 + Complex.normSq z₁ + Complex.normSq z₂
    0 < (star x * ((r : ℂ) * ((ρ : ℂ) - star z₁ * z₁)) * x +
      star x * ((r : ℂ) * -(star z₁ * z₂)) * y +
      star y * ((r : ℂ) * -(star z₂ * z₁)) * x +
      star y * ((r : ℂ) * ((ρ : ℂ) - star z₂ * z₂)) * y).re := by
  dsimp only
  have hnorm : 0 < Complex.normSq x + Complex.normSq y := by
    rcases hxy with hx | hy
    · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr hx) (Complex.normSq_nonneg y)
    · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg x) (Complex.normSq_pos.mpr hy)
  have heq : star x * ((r : ℂ) *
        (((1 + Complex.normSq z₁ + Complex.normSq z₂ : ℝ) : ℂ) - star z₁ * z₁)) * x +
      star x * ((r : ℂ) * -(star z₁ * z₂)) * y +
      star y * ((r : ℂ) * -(star z₂ * z₁)) * x +
      star y * ((r : ℂ) *
        (((1 + Complex.normSq z₁ + Complex.normSq z₂ : ℝ) : ℂ) - star z₂ * z₂)) * y =
      ((r * (Complex.normSq x + Complex.normSq y +
        Complex.normSq (star z₂ * x - star z₁ * y)) : ℝ) : ℂ) := by
    push_cast
    simp only [normSq_star_mul, star_sub, star_mul, star_star]
    ring
  rw [heq, Complex.ofReal_re]
  exact mul_pos hr (add_pos_of_pos_of_nonneg hnorm (Complex.normSq_nonneg _))

private theorem cp2_minor (z₁ z₂ : ℂ) (r : ℝ) :
    let ρ : ℝ := 1 + Complex.normSq z₁ + Complex.normSq z₂
    ((r : ℂ) * ((ρ : ℂ) - star z₁ * z₁)) * ((r : ℂ) * ((ρ : ℂ) - star z₂ * z₂)) -
      ((r : ℂ) * -(star z₁ * z₂)) * ((r : ℂ) * -(star z₂ * z₁)) =
      ((r ^ 2 * ρ : ℝ) : ℂ) := by
  dsimp only
  push_cast
  simp only [normSq_star_mul]
  ring

private theorem product_base_positive {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (x y : ℂ) (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < (star x * (r₁ : ℂ) * x + star x * 0 * y + star y * 0 * x +
      star y * (r₂ : ℂ) * y).re := by
  have heq : star x * (r₁ : ℂ) * x + star x * 0 * y + star y * 0 * x +
      star y * (r₂ : ℂ) * y = ((r₁ * Complex.normSq x + r₂ * Complex.normSq y : ℝ) : ℂ) := by
    push_cast
    simp only [normSq_star_mul]
    ring
  rw [heq, Complex.ofReal_re]
  rcases hxy with hx | hy
  · exact add_pos_of_pos_of_nonneg (mul_pos hr₁ (Complex.normSq_pos.mpr hx))
      (mul_nonneg hr₂.le (Complex.normSq_nonneg y))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hr₁.le (Complex.normSq_nonneg x))
      (mul_pos hr₂ (Complex.normSq_pos.mpr hy))

private def metricProperties (g : Matrix (Fin 3) (Fin 3) ℂ) (D : ℂ) : Prop :=
  (∀ i j : Fin 3, star (g i j) = g j i) ∧ g.det = D ∧
    (∀ v : Fin 3 → ℂ, v ≠ 0 →
      0 < (∑ i : Fin 3, ∑ j : Fin 3, star (v i) * g i j * v j).re)

private theorem cp2_properties {a : ℝ} (z₁ z₂ : ℂ) {w : ℂ} (ha : 0 < a) (hw : w ≠ 0) :
    metricProperties (localCP2Metric a z₁ z₂ w) 3 := by
  let ρ : ℝ := 1 + Complex.normSq z₁ + Complex.normSq z₂
  let s : ℝ := Real.log (ρ ^ 3 * Complex.normSq w)
  let fp : ℝ := calabiF' 2 a s
  let t : ℝ := calabiF'' 2 a s
  let r : ℝ := 3 * fp / ρ ^ 2
  let u : Fin 3 → ℂ := ![3 * star z₁ / (ρ : ℂ), 3 * star z₂ / (ρ : ℂ), w⁻¹]
  have hρ : 0 < ρ := by
    dsimp [ρ]
    linarith [Complex.normSq_nonneg z₁, Complex.normSq_nonneg z₂]
  have hn : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw
  obtain ⟨hfp, ht⟩ : 0 < fp ∧ 0 < t := fpos 2 ha s
  have hr : 0 < r := by dsimp only [r]; positivity
  have heq : localCP2Metric a z₁ z₂ w =
      extendMetric ((r : ℂ) * ((ρ : ℂ) - star z₁ * z₁))
        ((r : ℂ) * -(star z₁ * z₂)) ((r : ℂ) * -(star z₂ * z₁))
        ((r : ℂ) * ((ρ : ℂ) - star z₂ * z₂)) t u := by
    have hrC : (r : ℂ) = 3 * (fp : ℂ) / (ρ : ℂ) ^ 2 := by
      dsimp only [r]
      push_cast
      rfl
    have hscale (q : ℂ) :
        3 * (fp : ℂ) * q / (ρ : ℂ) ^ 2 = (3 * (fp : ℂ) / (ρ : ℂ) ^ 2) * q := by
      ring
    rw [hrC]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> first | rfl |
      exact congrArg₂ (fun x y : ℂ => x + y) (hscale _) rfl
  rw [heq]
  refine ⟨extend_hermitian _ _ _ _ _ _ ?_ ?_ ?_, ?_, extend_pos _ _ _ _ ht u ?_ ?_⟩
  · simp [star_mul, star_sub]
    ring
  · simp [star_mul, star_sub]
    ring
  · simp [star_mul]
    ring
  · rw [extend_det, cp2_minor]
    change ((r ^ 2 * ρ : ℝ) : ℂ) * (t : ℂ) * (Complex.normSq w⁻¹ : ℂ) = 3
    rw [Complex.normSq_inv]
    have hprod := fprod 2 ha s
    rw [show Real.exp s = ρ ^ 3 * Complex.normSq w from Real.exp_log (by positivity)] at hprod
    norm_num at hprod
    change fp ^ 2 * t = ρ ^ 3 * Complex.normSq w / 3 at hprod
    have hd : r ^ 2 * ρ * t * (Complex.normSq w)⁻¹ = 3 := calc
      _ = 9 * (fp ^ 2 * t) / (ρ ^ 3 * Complex.normSq w) := by
        dsimp only [r]
        field_simp [hρ.ne', hn.ne']
        ring
      _ = 3 := by
        rw [hprod]
        field_simp [hρ.ne', hn.ne']
        ring
    have hcast := congrArg Complex.ofReal hd
    push_cast at hcast ⊢
    exact hcast
  · change w⁻¹ ≠ 0
    exact inv_ne_zero hw
  · exact cp2_base_positive z₁ z₂ hr

private theorem product_properties {a : ℝ} (z₁ z₂ : ℂ) {w : ℂ} (ha : 0 < a) (hw : w ≠ 0) :
    metricProperties (localCP1CP1Metric a z₁ z₂ w) (4 / 3) := by
  let ρ₁ : ℝ := 1 + Complex.normSq z₁
  let ρ₂ : ℝ := 1 + Complex.normSq z₂
  let s : ℝ := Real.log (ρ₁ ^ 2 * ρ₂ ^ 2 * Complex.normSq w)
  let fp : ℝ := calabiF' 2 a s
  let t : ℝ := calabiF'' 2 a s
  let r₁ : ℝ := 2 * fp / ρ₁ ^ 2
  let r₂ : ℝ := 2 * fp / ρ₂ ^ 2
  let u : Fin 3 → ℂ := ![2 * star z₁ / (ρ₁ : ℂ), 2 * star z₂ / (ρ₂ : ℂ), w⁻¹]
  have hρ₁ : 0 < ρ₁ := by dsimp [ρ₁]; linarith [Complex.normSq_nonneg z₁]
  have hρ₂ : 0 < ρ₂ := by dsimp [ρ₂]; linarith [Complex.normSq_nonneg z₂]
  have hn : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw
  obtain ⟨hfp, ht⟩ : 0 < fp ∧ 0 < t := fpos 2 ha s
  have hr₁ : 0 < r₁ := by dsimp only [r₁]; positivity
  have hr₂ : 0 < r₂ := by dsimp only [r₂]; positivity
  have heq : localCP1CP1Metric a z₁ z₂ w = extendMetric (r₁ : ℂ) 0 0 (r₂ : ℂ) t u := by
    have h₁ : (r₁ : ℂ) = 2 * (fp : ℂ) / (ρ₁ : ℂ) ^ 2 := by
      dsimp only [r₁]
      push_cast
      rfl
    have h₂ : (r₂ : ℂ) = 2 * (fp : ℂ) / (ρ₂ : ℂ) ^ 2 := by
      dsimp only [r₂]
      push_cast
      rfl
    rw [h₁, h₂]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [heq]
  refine ⟨extend_hermitian _ _ _ _ _ _ (by simp) (by simp) (by simp), ?_,
    extend_pos _ _ _ _ ht u ?_ (product_base_positive hr₁ hr₂)⟩
  · rw [extend_det, zero_mul, sub_zero]
    change (r₁ : ℂ) * (r₂ : ℂ) * (t : ℂ) * (Complex.normSq w⁻¹ : ℂ) = 4 / 3
    rw [Complex.normSq_inv]
    have hprod := fprod 2 ha s
    rw [show Real.exp s = ρ₁ ^ 2 * ρ₂ ^ 2 * Complex.normSq w from Real.exp_log (by positivity)]
      at hprod
    norm_num at hprod
    change fp ^ 2 * t = ρ₁ ^ 2 * ρ₂ ^ 2 * Complex.normSq w / 3 at hprod
    have hd : r₁ * r₂ * t * (Complex.normSq w)⁻¹ = 4 / 3 := calc
      _ = 4 * (fp ^ 2 * t) / (ρ₁ ^ 2 * ρ₂ ^ 2 * Complex.normSq w) := by
        dsimp only [r₁, r₂]
        field_simp [hρ₁.ne', hρ₂.ne', hn.ne']
        ring
      _ = 4 / 3 := by
        rw [hprod]
        field_simp [hρ₁.ne', hρ₂.ne', hn.ne']

    have hcast := congrArg Complex.ofReal hd
    push_cast at hcast ⊢
    exact hcast
  · change w⁻¹ ≠ 0
    exact inv_ne_zero hw

end OMA.Aux_mo_212089

theorem OMA.solution : type_of% @OMA.S_mo_212089.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro m a _ ha
    exact OMA.Aux_mo_212089.isODE m ha
  · intro a z₁ z₂ w ha hw
    exact OMA.Aux_mo_212089.cp2_properties z₁ z₂ ha hw
  · intro a z₁ z₂ w ha hw
    exact OMA.Aux_mo_212089.product_properties z₁ z₂ ha hw
