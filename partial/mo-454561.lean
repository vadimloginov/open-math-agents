import OMAStatements.S_mo_454561
import Mathlib

-- ID: mo-454561
-- UTC: 2026-12-24T13:52:00Z
-- SHA: de3a074d6947bfc857953ae1ae546993fb601382
-- Upstream main: 95cb6837d330cf72537ba26162aa5bdceca37763
-- Model: GPT-6

open MeasureTheory OMA.S_mo_454561
open scoped ContDiff

/- Both Poisson terms are C². The sixth lemma reduces each successor
   step to the Green potential. The last lemma tests the second step
   along horizontal lines when f(0) = 0. What remains for a disproof
   is to exhibit admissible data violating its quadratic bound. -/

theorem OMA.partial_1 (N : ℕ) (φ : (Fin (N - 1) → ℝ) → ℝ) (ζ : Rn N → ℝ)
    (hφ : Measurable φ) (hp : ∀ y, 0 ≤ φ y) (hz : ContDiff ℝ ∞ ζ)
    (hc : HasCompactSupport ζ) (k : ℕ) (t : ℝ) (ht : 0 < t) :
    ContDiffOn ℝ 2 (fun x : Rn N => ∫ y : Fin (N - 1) → ℝ,
      poissonKernel N (x.1 - y) (x.2 + t) * phiK φ ζ k y) (halfSpace N) := by
  let Y := Fin (N - 1) → ℝ
  let a := (2 : ℝ) ^ (-(k : ℤ))
  have ha : a ≠ 0 := by unfold a; positivity
  let g := fun (x : Rn N) (z : Y) =>
    poissonKernel N (x.1 + z) (x.2 + t) * ζ (a • (-z, (0 : ℝ)))
  let K := (fun w : Rn N => -(a⁻¹ • w.1)) '' tsupport ζ
  have hK : IsCompact K := hc.image (by fun_prop)
  have hs : IsOpen (halfSpace N) := isOpen_lt continuous_const continuous_snd
  have hgs : ∀ x z, x ∈ halfSpace N → z ∉ K → g x z = 0 := by
    intro x z _ h
    apply mul_eq_zero_of_right
    by_contra hn
    apply h
    refine ⟨a • (-z, (0 : ℝ)), subset_tsupport ζ hn, ?_⟩
    change -(a⁻¹ • a • (-z)) = z
    rw [inv_smul_smul₀ ha, neg_neg]
  have hf : LocallyIntegrable (fun y => min (φ y) (k : ℝ)) volume := by
    apply (locallyIntegrable_const (k : ℝ)).mono (hφ.min measurable_const).aestronglyMeasurable
    filter_upwards with y
    rw [Real.norm_of_nonneg (le_min (hp y) (Nat.cast_nonneg k)), Real.norm_of_nonneg (Nat.cast_nonneg k)]
    exact min_le_right _ _
  have hg : ContDiffOn ℝ 2 (Function.uncurry g) (halfSpace N ×ˢ Set.univ) := by
    intro p h
    have hh : 0 < p.1.2 := h.1
    have hd : 0 < (∑ i, (p.1.1 + p.2) i ^ 2) + (p.1.2 + t) ^ 2 := by positivity
    apply ContDiffAt.contDiffWithinAt
    unfold Function.uncurry g OMA.S_mo_454561.poissonKernel
    apply ContDiffAt.mul
    · apply ContDiffAt.div
      · fun_prop
      · apply ContDiffAt.rpow
        · apply ContDiffAt.add
          · apply ContDiffAt.sum
            intros
            fun_prop
          · fun_prop
        · fun_prop
        · exact hd.ne'
      · exact (Real.rpow_pos_of_pos hd _).ne'
    · apply (hz.of_le (by exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top) : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt.comp
      fun_prop
  have H := contDiffOn_convolution_right_with_param_comp (𝕜 := ℝ) (n := 2)
    (ContinuousLinearMap.mul ℝ ℝ) (v := fun _ => (0 : Y)) contDiffOn_const hs hK hgs hf hg
  apply H.congr
  intro x _
  apply integral_congr_ae
  filter_upwards with y
  change _ = min (φ y) (k : ℝ) * g x (0 - y)
  unfold g phiK zetaK
  rw [zero_sub, neg_neg, ← sub_eq_add_neg]
  unfold a
  ring

theorem OMA.partial_2 (N : ℕ) (φ : (Fin (N - 1) → ℝ) → ℝ) (ζ : Rn N → ℝ)
    (hφ : Measurable φ) (hp : ∀ y, 0 ≤ φ y) (hz : ContDiff ℝ ∞ ζ)
    (hc : HasCompactSupport ζ) (k : ℕ) (t : ℝ) (ht : 0 < t) :
    ContDiffOn ℝ 2 (fun x => approxU N φ ζ (fun _ => 0) k x t) (halfSpace N) := by
  cases k with
  | zero => simp only [approxU]; exact contDiffOn_const
  | succ k =>
    simpa [-Nat.cast_add, approxU, fK, min_eq_left (Nat.cast_nonneg (α := ℝ) (k + 1))] using
      OMA.partial_1 N φ ζ hφ hp hz hc (k + 1) t ht

theorem OMA.partial_3 (N : ℕ) (hN : 2 ≤ N) (φ : (Fin (N - 1) → ℝ) → ℝ)
    (ζ : Rn N → ℝ) (f : ℝ → ℝ) (hp : ∀ y, 0 ≤ φ y)
    (hz : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) (hm : Monotone f) (h0 : 0 ≤ f 0)
    (k : ℕ) (x : Rn N) (hx : x ∈ halfSpace N) (t : ℝ) (ht : 0 < t) :
    0 ≤ approxU N φ ζ f k x t := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have ha : 0 < sphereArea N := by
    unfold sphereArea
    exact div_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity))
  have hP : ∀ z r, 0 < r → 0 ≤ OMA.S_mo_454561.poissonKernel N z r := by
    intro z r hr
    unfold OMA.S_mo_454561.poissonKernel
    positivity
  have hs : MeasurableSet (halfSpace N) :=
    (isOpen_lt continuous_const continuous_snd).measurableSet
  induction k generalizing x t with
  | zero => simp [approxU]
  | succ k ih =>
    have hF (y : Rn N) (hy : y ∈ halfSpace N) (s : ℝ) (hs : 0 < s) :
        0 ≤ fK f ζ (k + 1) y (approxU N φ ζ f k y s) :=
      mul_nonneg (hz _).1 (le_min (h0.trans (hm (ih y hy s hs))) (Nat.cast_nonneg _))
    change 0 < x.2 at hx
    rw [approxU]
    refine add_nonneg (add_nonneg (integral_nonneg fun y => ?_) (integral_nonneg_of_ae ?_))
      (integral_nonneg_of_ae ?_)
    · exact mul_nonneg (hP _ _ (by positivity))
        (mul_nonneg (hz _).1 (le_min (hp y) (Nat.cast_nonneg _)))
    · have : NullSingletonClass (volume : Measure (Rn N)) := by
        unfold Rn
        rw [Measure.volume_eq_prod]
        infer_instance
      filter_upwards [ae_restrict_mem hs, ae_restrict_of_ae ((volume : Measure (Rn N)).ae_ne x)] with y hy hne
      refine mul_nonneg ?_ (hF y hy t ht)
      change 0 < y.2 at hy
      have hd : 0 < eucNorm (x - y) := by
        apply Real.sqrt_pos_of_pos
        unfold eucSqNorm
        by_cases he : x.2 = y.2
        · have hh : x.1 ≠ y.1 := fun e => hne (Prod.ext e he).symm
          obtain ⟨i, hi⟩ := Function.ne_iff.mp hh
          apply add_pos_of_pos_of_nonneg _ (sq_nonneg _)
          apply Finset.sum_pos' (fun _ _ => sq_nonneg _)
          exact ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.mpr hi)⟩
        · exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (sq_pos_of_ne_zero (sub_ne_zero.mpr he))
      have hl : eucNorm (x - y) ≤ eucNorm (x - reflect y) := by
        apply Real.sqrt_le_sqrt
        unfold eucSqNorm reflect
        simp only [Prod.fst_sub, Prod.snd_sub]
        refine add_le_add le_rfl ?_
        nlinarith [mul_pos hx hy]
      unfold greenFun
      split
      · exact mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div hd).mpr hl))
      · have hb : (2 : ℝ) ≤ N := by exact_mod_cast hN
        exact mul_nonneg (div_nonneg zero_le_one (mul_nonneg (sub_nonneg.mpr hb) ha.le))
          (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hd hl (sub_nonpos.mpr hb)))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hst
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem hs] with y hy
      refine mul_nonneg (hP _ _ ?_) (hF y hy s hst.1)
      change 0 < y.2 at hy
      linarith [hst.2]

theorem OMA.partial_4 (N : ℕ) (φ : (Fin (N - 1) → ℝ) → ℝ)
    (ζ : Rn N → ℝ) (f : ℝ → ℝ) (hp : Measurable φ)
    (hz : Continuous ζ) (hf : Continuous f) (k : ℕ) :
    Measurable (fun p : Rn N × ℝ => approxU N φ ζ f k p.1 p.2) := by
  induction k with
  | zero => simp only [approxU]; exact measurable_const
  | succ k ih =>
    have hu : Measurable (Function.uncurry (approxU N φ ζ f k)) := ih
    simp only [approxU]
    apply Measurable.add
    · apply Measurable.add
      · apply StronglyMeasurable.measurable
        apply StronglyMeasurable.integral_prod_right
        apply Measurable.stronglyMeasurable
        unfold Function.uncurry OMA.S_mo_454561.poissonKernel phiK zetaK
        fun_prop
      · apply StronglyMeasurable.measurable
        apply StronglyMeasurable.integral_prod_right
        apply Measurable.stronglyMeasurable
        unfold Function.uncurry greenFun eucNorm eucSqNorm reflect fK zetaK
        simp only [Prod.fst_sub, Prod.snd_sub]
        split <;> fun_prop (disch := assumption)
    · simp_rw [← integral_indicator measurableSet_Ioo]
      apply StronglyMeasurable.measurable
      apply StronglyMeasurable.integral_prod_right
      apply Measurable.stronglyMeasurable
      unfold Function.uncurry Set.indicator
      apply Measurable.ite
      · exact (measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_fst.snd)
      · apply StronglyMeasurable.measurable
        apply StronglyMeasurable.integral_prod_right
        apply Measurable.stronglyMeasurable
        unfold Function.uncurry OMA.S_mo_454561.poissonKernel fK zetaK
        fun_prop (disch := assumption)
      · exact measurable_const

set_option maxHeartbeats 1600000 in
theorem OMA.partial_5 (N : ℕ) (ζ : Rn N → ℝ) (hz : ContDiff ℝ ∞ ζ)
    (hc : HasCompactSupport ζ) (k : ℕ) (t : ℝ)
    (q : ℝ × Rn N → ℝ) (hq : Measurable q)
    (hp : ∀ s ∈ Set.Ioo 0 t, ∀ y ∈ halfSpace N, 0 ≤ q (s, y)) :
    ContDiffOn ℝ 2 (fun x : Rn N =>
      ∫ s in Set.Ioo (0 : ℝ) t, ∫ y in halfSpace N,
        poissonKernel N (x.1 - y.1) (x.2 + y.2 + t - s) *
          (zetaK ζ k y * min (q (s, y)) (k : ℝ))) (halfSpace N) := by
  let S := Set.Ioo (0 : ℝ) t ×ˢ halfSpace N
  have hs : IsOpen (halfSpace N) := isOpen_lt continuous_const continuous_snd
  have hS : MeasurableSet S := measurableSet_Ioo.prod hs.measurableSet
  let b := S.indicator (fun z => min (q z) (k : ℝ))
  have hb : LocallyIntegrable b volume := by
    apply (locallyIntegrable_const (k : ℝ)).mono
      (((hq.min measurable_const).indicator hS).aestronglyMeasurable)
    filter_upwards with z
    by_cases h : z ∈ S
    · rw [Set.indicator_of_mem h, Real.norm_of_nonneg (le_min (hp _ h.1 _ h.2) (Nat.cast_nonneg k)),
        Real.norm_of_nonneg (Nat.cast_nonneg k)]
      exact min_le_right _ _
    · rw [Set.indicator_of_notMem h, norm_zero]
      exact norm_nonneg _
  let a := (2 : ℝ) ^ (-(k : ℤ))
  have ha : a ≠ 0 := by unfold a; positivity
  let K := Set.Icc (-t - 1) (1 : ℝ) ×ˢ
    ((fun w : Rn N => -(a⁻¹ • w)) '' tsupport ζ)
  have hK : IsCompact K := isCompact_Icc.prod (hc.image (by fun_prop))
  let r := fun (x : Rn N) (z : (ℝ × Rn N)) => x.2 - z.2.2 + t + z.1
  let u := fun (x : Rn N) (z : (ℝ × Rn N)) => r x z +
    (x.2 - r x z) * Real.smoothTransition ((x.2 - r x z) / x.2)
  let g := fun (x : Rn N) (z : (ℝ × Rn N)) =>
    poissonKernel N (x.1 + z.2.1) (u x z) * ζ (a • (-z.2)) *
      Real.smoothTransition (1 - z.1) * Real.smoothTransition (t + z.1 + 1)
  have hgs : ∀ x z, x ∈ halfSpace N → z ∉ K → g x z = 0 := by
    intro x z _ h
    by_cases h₁ : z.1 ∈ Set.Icc (-t - 1) (1 : ℝ)
    · have he : ζ (a • (-z.2)) = 0 := by
        by_contra hn
        apply h
        refine ⟨h₁, a • (-z.2), subset_tsupport ζ hn, ?_⟩
        change -(a⁻¹ • a • (-z.2)) = z.2
        rw [inv_smul_smul₀ ha, neg_neg]
      simp only [g, he, mul_zero, zero_mul]
    · simp only [Set.mem_Icc, not_and_or, not_le] at h₁
      rcases h₁ with hl | hr
      · simp [g, Real.smoothTransition.zero_of_nonpos (show t + z.1 + 1 ≤ 0 by linarith)]
      · simp [g, Real.smoothTransition.zero_of_nonpos (show 1 - z.1 ≤ 0 by linarith)]
  have hg : ContDiffOn ℝ 2 (Function.uncurry g) (halfSpace N ×ˢ Set.univ) := by
    intro p h
    have hh : 0 < p.1.2 := h.1
    have hu : 0 < u p.1 p.2 := by
      unfold u
      by_cases h₁ : r p.1 p.2 ≤ 0
      · rw [Real.smoothTransition.one_of_one_le ((one_le_div hh).mpr (by linarith))]
        linarith
      by_cases h₂ : p.1.2 ≤ r p.1 p.2
      · rw [Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₂) hh.le)]
        linarith
      exact add_pos_of_pos_of_nonneg (lt_of_not_ge h₁)
        (mul_nonneg (sub_nonneg.mpr (le_of_not_ge h₂)) (Real.smoothTransition.nonneg _))
    have ht' : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff (n := 2)
    have hu' : ContDiffAt ℝ 2 (Function.uncurry u) p := by
      unfold Function.uncurry u r
      fun_prop (disch := exact hh.ne')
    have hd : 0 < (∑ i, (p.1.1 + p.2.2.1) i ^ 2) + (u p.1 p.2) ^ 2 := by positivity
    apply ContDiffAt.contDiffWithinAt
    unfold Function.uncurry g OMA.S_mo_454561.poissonKernel
    refine ContDiffAt.mul (ContDiffAt.mul (ContDiffAt.mul ?_ ?_) ?_) ?_
    · apply ContDiffAt.div
      · exact (contDiffAt_const.mul hu')
      · apply ContDiffAt.rpow
        · apply ContDiffAt.add
          · apply ContDiffAt.sum
            intros
            fun_prop
          · exact hu'.pow 2
        · fun_prop
        · exact hd.ne'
      · exact (Real.rpow_pos_of_pos hd _).ne'
    · apply (hz.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))).contDiffAt.comp
      fun_prop
    · fun_prop
    · fun_prop
  let L := ContinuousLinearMap.mul ℝ ℝ
  have H := contDiffOn_convolution_right_with_param_comp (𝕜 := ℝ) (n := 2)
    L (v := fun _ => (0 : (ℝ × Rn N))) contDiffOn_const hs hK hgs hb hg
  apply H.congr
  intro x hx
  have hgx : Continuous (g x) :=
    hg.continuousOn.comp_continuous (f := fun z : (ℝ × Rn N) => (x,z)) (by fun_prop)
      (fun z => ⟨hx, Set.mem_univ _⟩)
  have hc' : HasCompactSupport (g x) :=
    exists_compact_iff_hasCompactSupport.mp ⟨K, hK, fun z => hgs x z hx⟩
  have hi := (hc'.convolutionExists_right L hb hgx 0).integrable
  unfold convolution
  rw [Measure.volume_eq_prod ℝ (Rn N), integral_prod _ hi]
  rw [← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards with s
  by_cases hst : s ∈ Set.Ioo 0 t
  · rw [Set.indicator_of_mem hst, ← integral_indicator hs.measurableSet]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ halfSpace N
    · have he : (s,y) ∈ S := ⟨hst,hy⟩
      rw [Set.indicator_of_mem hy]
      change _ = b (s,y) * g x (0 - (s,y))
      unfold b g
      rw [Set.indicator_of_mem he, zero_sub]
      have hxy : 0 < y.2 := hy
      have hxx : 0 < x.2 := hx
      have hr : r x (-(s,y)) = x.2 + y.2 + t - s := by
        simp [r, sub_eq_add_neg]
      have hu : u x (-(s,y)) = x.2 + y.2 + t - s := by
        unfold u
        rw [hr, Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith [hst.2]) hxx.le), mul_zero, add_zero]
      rw [hu]
      simp only [Prod.fst_neg, Prod.snd_neg, neg_neg, ← sub_eq_add_neg,
        Real.smoothTransition.one_of_one_le (show 1 ≤ 1 - -s by linarith [hst.1]),
        Real.smoothTransition.one_of_one_le (show 1 ≤ t - s + 1 by linarith [hst.2])]
      unfold zetaK a
      ring
    · have he : (s,y) ∉ S := fun h => hy h.2
      simp [b, he, hy, L]
  · have he : ∀ y, (s,y) ∉ S := fun _ h => hst h.1
    simp [b, he, hst, L]

theorem OMA.partial_6 (N : ℕ) (hN : 2 ≤ N) (φ : (Fin (N - 1) → ℝ) → ℝ)
    (ζ : Rn N → ℝ) (f : ℝ → ℝ) (hφ : Measurable φ) (hp : ∀ y, 0 ≤ φ y)
    (hz : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ)
    (hb : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) (hf : Continuous f) (hm : Monotone f)
    (h0 : 0 ≤ f 0) (k : ℕ) (t : ℝ) (ht : 0 < t) :
    ContDiffOn ℝ 2 (fun x => approxU N φ ζ f (k + 1) x t) (halfSpace N) ↔
    ContDiffOn ℝ 2 (fun x => ∫ y in halfSpace N,
      greenFun N x y * fK f ζ (k + 1) y (approxU N φ ζ f k y t)) (halfSpace N) := by
  have hA := OMA.partial_1 N φ ζ hφ hp hz hc (k + 1) t ht
  have hU := OMA.partial_4 N φ ζ f hφ hz.continuous hf k
  have hC := OMA.partial_5 N ζ hz hc (k + 1) t
    (fun p => f (approxU N φ ζ f k p.2 p.1))
    (hf.measurable.comp (hU.comp measurable_swap))
    (fun s hs y hy => h0.trans (hm (OMA.partial_3 N hN φ ζ f hp hb hm h0 k y hy s hs.1)))
  simp only [approxU, fK]
  constructor
  · intro h
    simpa only [add_sub_cancel_right, add_sub_cancel_left] using (h.sub hC).sub hA
  · intro h
    exact (hA.add h).add hC

open Filter Topology

theorem OMA.partial_7 (F : ℝ → ℝ) (h : ContDiff ℝ 2 F) :
    ∃ C : ℝ, ∀ᶠ r : ℝ in 𝓝 0, |F r + F (-r) - 2 * F 0| ≤ C * r ^ 2 := by
  have H := (taylor_isLittleO_univ (x₀ := 0) (n := 2) h).bound (show (0 : ℝ) < 1 by norm_num)
  have H' := (continuous_neg.tendsto (0 : ℝ))
  rw [neg_zero] at H'
  let d := iteratedDerivWithin 2 F Set.univ 0
  refine ⟨2 + |d|, ?_⟩
  filter_upwards [H, H'.eventually H] with r hr hs
  have he (z : ℝ) : taylorWithinEval F 2 Set.univ 0 z =
      F 0 + z * iteratedDerivWithin 1 F Set.univ 0 + z^2 * d / 2 := by
    unfold d
    norm_num [taylorWithinEval_succ, taylor_within_zero_eval]
    ring
  simp only [he, Real.norm_eq_abs, sub_zero, one_mul, neg_sq, abs_of_nonneg (sq_nonneg r)] at hr hs
  have hd := mul_le_mul_of_nonneg_left (le_abs_self d) (sq_nonneg r)
  have hd' := mul_le_mul_of_nonneg_left (neg_le_abs d) (sq_nonneg r)
  rw [abs_le] at hr hs ⊢
  constructor <;> linarith

theorem OMA.partial_8 (N : ℕ) (hN : 2 ≤ N) (φ : (Fin (N - 1) → ℝ) → ℝ)
    (ζ : Rn N → ℝ) (f : ℝ → ℝ) (hφ : Measurable φ) (hp : ∀ y, 0 ≤ φ y)
    (hz : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ)
    (hb : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) (hf : Continuous f) (hm : Monotone f)
    (h0 : f 0 = 0) (t : ℝ) (ht : 0 < t)
    (x : Rn N) (hx : x ∈ halfSpace N) (v : Fin (N - 1) → ℝ)
    (h : ContDiffOn ℝ 2 (fun y => approxU N φ ζ f 2 y t) (halfSpace N)) :
    let P := fun y : Rn N => ∫ z : Fin (N - 1) → ℝ,
      poissonKernel N (y.1 - z) (y.2 + t) * phiK φ ζ 1 z
    let V := fun r : ℝ => ∫ y in halfSpace N,
      greenFun N (x.1 + r • v, x.2) y * fK f ζ 2 y (P y)
    ∃ C : ℝ, ∀ᶠ r : ℝ in 𝓝 0, |V r + V (-r) - 2 * V 0| ≤ C * r ^ 2 := by
  intro P V
  have H := (OMA.partial_6 N hN φ ζ f hφ hp hz hc hb hf hm h0.ge 1 t ht).mp h
  have he (y : Rn N) : approxU N φ ζ f 1 y t = P y := by
    simp [approxU, fK, h0, P]
  simp_rw [he] at H
  apply OMA.partial_7
  rw [← contDiffOn_univ]
  exact H.comp (f := fun r : ℝ => (x.1 + r • v, x.2)) (by fun_prop) (fun _ _ => hx)
