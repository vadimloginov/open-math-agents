import OMAStatements.S_arxiv_2611_26544
import Mathlib

-- ID: arxiv-2611.26544
-- UTC: 2026-12-26T09:54:31Z
-- SHA: 84c226423ddd826af5e2628977771286bbab725e
-- Model: GPT-6
-- Missing: the stochastic comparison estimate with vanishing total error,
-- localization bounds, and the construction of a strong solution.
open OMA.S_arxiv_2611_26544 MeasureTheory Filter Topology
open scoped ENNReal NNReal

theorem OMA.partial_1 {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    (Y : ℝ → ℝ) (pos : ∀ t ∈ Set.Icc 0 T, 0 ≤ Y t)
    (bd : ∃ B, ∀ t ∈ Set.Icc 0 T, Y t ≤ B)
    (est : ∀ t ∈ Set.Icc 0 T, ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, Y t ≤ L * (∫ s in Set.Ioc 0 t, Y s) + e n) :
    ∀ t ∈ Set.Icc 0 T, Y t = 0 := by
  have gr (t : ℝ) (ht : t ∈ Set.Icc 0 T) : Y t ≤ L * (∫ s in Set.Ioc 0 t, Y s) := by
    obtain ⟨e,he,h⟩ := est t ht
    simpa using ge_of_tendsto (he.const_add (L * (∫ s in Set.Ioc 0 t, Y s))) h
  let δ := 1 / (L+1)
  have hd : 0 < δ := by unfold δ; positivity
  have hl : L * δ < 1 := by
    unfold δ
    rw [← mul_div_assoc, mul_one, div_lt_iff₀ (by linarith)]
    linarith
  obtain ⟨B,hB⟩ := bd
  have step (n : ℕ) : ∀ t ∈ Set.Icc 0 T, t ≤ (n:ℝ) * δ → Y t = 0 := by
    induction n with
    | zero =>
      intro t ht h
      simp only [Nat.cast_zero, zero_mul] at h
      have et := h.antisymm ht.1
      subst t
      exact le_antisymm (by simpa using gr 0 ht) (pos 0 ht)
    | succ n ih =>
      let a := (n:ℝ) * δ
      have ha : 0 ≤ a := by unfold a; positivity
      let S := Y '' (Set.Icc 0 T ∩ Set.Iic (a+δ))
      have sb : BddAbove S := by
        refine ⟨B, ?_⟩
        rintro _ ⟨t,ht,rfl⟩
        exact hB t ht.1
      have sn : Y 0 ∈ S := ⟨0,⟨⟨le_rfl,hT⟩,show 0 ≤ a+δ by linarith⟩,rfl⟩
      have sp : 0 ≤ sSup S := (pos 0 ⟨le_rfl,hT⟩).trans (le_csSup sb sn)
      have bound : sSup S ≤ L * δ * sSup S := by
        apply csSup_le ⟨_,sn⟩
        rintro _ ⟨t,⟨ht,ht'⟩,rfl⟩
        change t ≤ a+δ at ht'
        by_cases hta : t ≤ a
        · rw [ih t ht hta]; positivity
        have eq : (∫ s in Set.Ioc 0 t, Y s) = ∫ s in Set.Ioc a t, Y s := by
          rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
          apply integral_congr_ae
          apply Eventually.of_forall
          intro s
          by_cases hs : s ∈ Set.Ioc a t
          · rw [Set.indicator_of_mem hs, Set.indicator_of_mem
              (show s ∈ Set.Ioc 0 t from ⟨ha.trans_lt hs.1,hs.2⟩)]
          rw [Set.indicator_of_notMem hs]
          by_cases h : s ∈ Set.Ioc 0 t
          · rw [Set.indicator_of_mem h]
            exact ih s ⟨h.1.le,h.2.trans ht.2⟩ (le_of_not_gt fun h' => hs ⟨h',h.2⟩)
          exact Set.indicator_of_notMem h _
        have im : (∫ s in Set.Ioc a t, Y s) ≤ ∫ _s in Set.Ioc a t, sSup S := by
          apply integral_mono_of_nonneg _ (integrable_const _)
          · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            exact le_csSup sb ⟨s,⟨⟨ha.trans hs.1.le,hs.2.trans ht.2⟩,hs.2.trans ht'⟩,rfl⟩
          · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            exact pos s ⟨ha.trans hs.1.le,hs.2.trans ht.2⟩
        rw [setIntegral_const,Real.volume_real_Ioc,smul_eq_mul] at im
        apply (gr t ht).trans
        rw [eq,mul_assoc]
        exact mul_le_mul_of_nonneg_left (im.trans (mul_le_mul_of_nonneg_right
          (max_le (by linarith) hd.le) sp)) hL
      have sz : sSup S ≤ 0 := by nlinarith
      intro t ht ht'
      rw [Nat.cast_succ,add_mul,one_mul] at ht'
      exact le_antisymm ((le_csSup sb ⟨t,⟨ht,ht'⟩,rfl⟩).trans sz) (pos t ht)
  obtain ⟨n,hn⟩ := exists_nat_gt (T/δ)
  exact fun t ht => step n t ht (ht.2.trans (div_lt_iff₀ hd |>.mp hn).le)

variable {Ω : Type} [a : MeasurableSpace Ω] {μ : Measure Ω}
  {F : Filtration Time a} {W : Rectangle → Ω → ℝ} {b σ : Coefficient}
  {u₀ : ℝ → ℝ} {u v : OMA.S_arxiv_2611_26544.Field Ω}

theorem OMA.partial_2 (hu : Solves μ F W b σ u₀ u) (t : Time) :
    Measurable (fun p : Ω × ℝ => u t p.2 p.1) := by
  have hp : F.predictable ≤ (inferInstance : MeasurableSpace (Time × Ω)) := by
    apply measurableSpace_le_predictable_of_measurableSet
    · exact fun A hA => (measurableSet_singleton _).prod (F.le _ _ hA)
    · exact fun i A hA => measurableSet_Ioi.prod (F.le _ _ hA)
  have ht : @Measurable (Ω × ℝ) (Time × Ω) inferInstance F.predictable
      (fun z => (t,z.1)) :=
    (measurable_const.prodMk measurable_fst).mono le_rfl hp
  exact hu.1.comp (ht.prodMk measurable_snd)

theorem OMA.partial_3 {w : Time → ℝ → ℝ} (hw : ContinuousTemperedPath w) (x : ℝ) :
    Continuous (fun t => w t x) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply Metric.continuousAt_iff.mpr
  intro ε he
  obtain ⟨δ,hd,h⟩ := hw.2 t 1 (Real.exp (-1 * |x|) * ε) one_pos (by positivity)
  refine ⟨δ,hd,fun s hs => ?_⟩
  rw [Real.dist_eq]
  exact lt_of_mul_lt_mul_left (h s hs x) (Real.exp_pos _).le

theorem OMA.partial_4 (hu : Solves μ F W b σ u₀ u) (hv : Solves μ F W b σ u₀ v)
    (ρ : ℝ → ℝ) (hc : Continuous ρ) (hp : ∀ x, 0 < ρ x)
    (zero : ∀ t : Time, (∫⁻ ω, ∫⁻ x : ℝ, ENNReal.ofReal
      (ρ x * |u t x ω - v t x ω|) ∂volume ∂μ) = 0) :
    ∀ᵐ ω ∂μ, ∀ t x, u t x ω = v t x ω := by
  have fixed (t : Time) : ∀ᵐ ω ∂μ, ∀ x, u t x ω = v t x ω := by
    have hm : Measurable (fun p : Ω × ℝ =>
        ENNReal.ofReal (ρ p.2 * |u t p.2 p.1 - v t p.2 p.1|)) :=
      ((hc.measurable.comp measurable_snd).mul
        ((OMA.partial_2 hu t).sub (OMA.partial_2 hv t)).abs).ennreal_ofReal
    have h := (lintegral_eq_zero_iff (hm.lintegral_prod_right' (ν := volume))).mp (zero t)
    filter_upwards [h,hu.2.1,hv.2.1] with ω hω h₁ h₂
    have cu : Continuous (fun x => u t x ω) := (h₁.1.1 t).1
    have cv : Continuous (fun x => v t x ω) := (h₂.1.1 t).1
    have he := (lintegral_eq_zero_iff
      (hc.mul (cu.sub cv).abs).measurable.ennreal_ofReal (μ := volume)).mp hω
    suffices (fun x => u t x ω) = (fun x => v t x ω) from congrFun this
    apply Measure.eq_of_ae_eq (μ := volume) _ cu cv
    filter_upwards [he] with x hx
    change ENNReal.ofReal (ρ x * |u t x ω - v t x ω|) = 0 at hx
    by_contra hn
    exact (not_lt_of_ge (ENNReal.ofReal_eq_zero.mp hx))
      (mul_pos (hp x) (abs_pos.mpr (sub_ne_zero.mpr hn)))
  have count : ∀ᵐ ω ∂μ, ∀ n : ℕ, ∀ x, u (TopologicalSpace.denseSeq Time n) x ω =
      v (TopologicalSpace.denseSeq Time n) x ω := ae_all_iff.mpr fun n => fixed _
  filter_upwards [count,hu.2.1,hv.2.1] with ω hω h₁ h₂
  intro t x
  exact congrFun ((TopologicalSpace.denseRange_denseSeq Time).equalizer
    (OMA.partial_3 h₁.1 x) (OMA.partial_3 h₂.1 x) (funext fun n => hω n x)) t

-- A localized version of the last step of Proposition 3.1.
theorem OMA.partial_5 (hu : Solves μ F W b σ u₀ u) (hv : Solves μ F W b σ u₀ v)
    (ρ : ℝ → ℝ) (hc : Continuous ρ) (hp : ∀ x, 0 < ρ x)
    (localize : ∀ T : Time, ∃ (E : ℕ → Set Ω) (Y : ℕ → ℝ → ℝ) (L : ℝ),
      0 ≤ L ∧ (∀ᵐ ω ∂μ, ∃ n, ω ∈ E n) ∧ ∀ n : ℕ,
      MeasurableSet (E n) ∧
      (∀ s ∈ Set.Icc (0:ℝ) T, 0 ≤ Y n s) ∧
      (∃ B, ∀ s ∈ Set.Icc (0:ℝ) T, Y n s ≤ B) ∧
      (∀ t : Time, t ≤ T → ∃ C : ℝ,
        (∫⁻ ω in E n, ∫⁻ x : ℝ, ENNReal.ofReal (ρ x * |u t x ω - v t x ω|) ∂volume ∂μ)
          ≤ ENNReal.ofReal (C * Y n t)) ∧
      (∀ t ∈ Set.Icc (0:ℝ) T, ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
        ∀ᶠ k in atTop, Y n t ≤ L * (∫ s in Set.Ioc 0 t, Y n s) + e k)) :
    ∀ᵐ ω ∂μ, ∀ t x, u t x ω = v t x ω := by
  apply OMA.partial_4 hu hv ρ hc hp
  intro t
  obtain ⟨E,Y,L,hL,cover,he⟩ := localize t
  let Z := fun ω => ∫⁻ x : ℝ, ENNReal.ofReal (ρ x * |u t x ω - v t x ω|)
  have hm : Measurable (fun p : Ω × ℝ =>
      ENNReal.ofReal (ρ p.2 * |u t p.2 p.1 - v t p.2 p.1|)) :=
    ((hc.measurable.comp measurable_snd).mul
      ((OMA.partial_2 hu t).sub (OMA.partial_2 hv t)).abs).ennreal_ofReal
  have mz : Measurable Z := hm.lintegral_prod_right'
  have all : ∀ᵐ ω ∂μ, ∀ n, ω ∈ E n → Z ω = 0 := by
    apply ae_all_iff.mpr
    intro n
    obtain ⟨me,pos,bd,major,est⟩ := he n
    have yz := OMA.partial_1 t.2 hL (Y n) pos bd est t ⟨t.2,le_rfl⟩
    obtain ⟨C,hC⟩ := major t le_rfl
    rw [yz,mul_zero,ENNReal.ofReal_zero] at hC
    apply (ae_restrict_iff' me).mp
    exact (lintegral_eq_zero_iff mz).mp (le_bot_iff.mp hC)
  apply (lintegral_eq_zero_iff mz).mpr
  filter_upwards [all,cover] with ω hall hcov
  obtain ⟨n,hn⟩ := hcov
  exact hall n hn

-- Critical exponent estimate. k is the inverse fourth root of the mesh.
theorem OMA.partial_6 {A D J k : ℝ} (hk : 0 ≤ k)
    (h : |A| ≤ J * |D| ^ (3/4 : ℝ)) :
    k^3 * (|D| * max 0 (|A/D| - k/2)) ≤ 8 * J^4 := by
  by_cases hd : D = 0
  · rw [hd,abs_zero,zero_mul,mul_zero]; positivity
  by_cases ht : |A/D| ≤ k/2
  · rw [max_eq_left (sub_nonpos.mpr ht),mul_zero,mul_zero]; positivity
  have hd' := abs_pos.mpr hd
  have crit : |A/D| ^ 3 * |A| ≤ J ^ 4 := by
    have hh := pow_le_pow_left₀ (abs_nonneg A) h 4
    rw [mul_pow,← Real.rpow_mul_natCast hd'.le,
        show (3/4:ℝ) * ↑(4:ℕ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast] at hh
    rw [abs_div,div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    simpa only [← pow_succ] using hh
  have small : |D| * max 0 (|A/D| - k/2) ≤ |A| := by
    calc
      _ ≤ |D| * |A/D| := mul_le_mul_of_nonneg_left
        (max_le (abs_nonneg _) (by linarith)) hd'.le
      _ = |A| := by rw [abs_div,mul_div_cancel₀ _ hd'.ne']
  calc
    _ ≤ k^3 * |A| := mul_le_mul_of_nonneg_left small (by positivity)
    _ ≤ (2 * |A/D|)^3 * |A| := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hk (by linarith) 3) (abs_nonneg _)
    _ = 8 * (|A/D|^3 * |A|) := by ring
    _ ≤ _ := by linarith

-- The measure can include the spatial weight, time and probability.
theorem OMA.partial_7 {S : Type*} [MeasurableSpace S] (ν : Measure S)
    {A D J : S → ℝ} (ma : Measurable A) (md : Measurable D)
    (h : ∀ᵐ s ∂ν, |A s| ≤ J s * |D s| ^ (3/4 : ℝ))
    (hi : Integrable (fun s => J s ^ 8) ν)
    {k : ℕ → ℝ} (hk : ∀ n, 0 ≤ k n) (kt : Tendsto k atTop atTop) :
    Tendsto (fun n => ∫ s, (k n ^ 3 *
      (|D s| * max 0 (|A s / D s| - k n / 2))) ^ 2 ∂ν) atTop (𝓝 0) := by
  let R (n : ℕ) (s : S) := k n ^ 3 * (|D s| * max 0 (|A s / D s| - k n / 2))
  have mr (n : ℕ) : Measurable (fun s => (R n s)^2) := by
    unfold R
    fun_prop
  have bound (n : ℕ) : ∀ᵐ s ∂ν, ‖(R n s)^2‖ ≤ 64 * J s ^ 8 := by
    filter_upwards [h] with s hs
    have p : 0 ≤ R n s := by
      have := hk n
      unfold R
      positivity
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ (8 * J s ^ 4)^2 := pow_le_pow_left₀ p (OMA.partial_6 (hk n) hs) 2
      _ = _ := by ring
  have lim : ∀ᵐ s ∂ν, Tendsto (fun n => (R n s)^2) atTop (𝓝 (0:ℝ)) := by
    apply Eventually.of_forall
    intro s
    apply tendsto_const_nhds.congr'
    filter_upwards [kt.eventually (eventually_ge_atTop (2 * |A s / D s|))] with n hn
    simp [R,max_eq_left (show |A s / D s| - k n / 2 ≤ 0 by linarith)]
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (μ := ν) (F := fun n s => (R n s)^2) (f := fun _ => (0:ℝ))
    _ (fun n => (mr n).aestronglyMeasurable) (hi.const_mul 64) bound lim

-- A single envelope for all differences, including those outside the local range.
theorem OMA.partial_8 (bounds : CoefficientBounds b σ) (T : Time) :
    ∃ C K A m : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ 0 ≤ A ∧ 0 ≤ m ∧
    ∀ t : Time, t ≤ T → ∀ x z w : ℝ,
      |σ t x z - σ t x w| ≤
        (C * (2 + |z| + |w|) + K * Real.exp (A * |x|) * (1 + |z| + |w|) ^ m) *
          |z-w| ^ (3/4 : ℝ) := by
  obtain ⟨_,_,γ,hγ,_,H⟩ := bounds
  obtain ⟨C,L,K,A,m,hC,_,hK,hA,hm,B⟩ := H T
  refine ⟨C,K,A,m,hC,hK,hA,hm,?_⟩
  intro t ht x z w
  have hc : 0 ≤ C * (2 + |z| + |w|) := by positivity
  have hk : 0 ≤ K * Real.exp (A * |x|) * (1 + |z| + |w|) ^ m := by positivity
  rcases eq_or_ne z w with rfl | ne
  · rw [sub_self,abs_zero]; positivity
  by_cases small : |z-w| ≤ 1
  · exact ((B t ht x z w).2.2 small).trans
      (mul_le_mul (le_add_of_nonneg_left hc)
        (Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr (sub_ne_zero.mpr ne)) small hγ)
        (by positivity) (add_nonneg hc hk))
  have large := Real.one_le_rpow (lt_of_not_ge small).le (show (0:ℝ) ≤ 3/4 by norm_num)
  have lin : |σ t x z - σ t x w| ≤ C * (2 + |z| + |w|) := by
    linarith [(B t ht x z w).1,(B t ht x w z).1,abs_nonneg (b t x z),abs_nonneg (b t x w),
      abs_sub (σ t x z) (σ t x w)]
  exact lin.trans ((le_add_of_nonneg_right hk).trans
    (le_mul_of_one_le_right (add_nonneg hc hk) large))
