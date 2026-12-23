import OMAStatements.S_mo_429829
import Mathlib

-- Problem: mo-429829
-- Upstream: https://mathoverflow.net/questions/429829
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Filter MeasureTheory
open scoped ContDiff InnerProductSpace Topology


namespace Mono

theorem haarH (n : ℕ) : (Measure.hausdorffMeasure (n : ℝ) :
    Measure (EuclideanSpace ℝ (Fin n))).IsAddHaarMeasure := by
  simpa using MeasureTheory.isAddHaarMeasure_hausdorffMeasure (E := EuclideanSpace ℝ (Fin n))

theorem det_rank_one {n : ℕ} (c : ℝ) (q : EuclideanSpace ℝ (Fin n)) :
    LinearMap.det ((LinearMap.id : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) +
      ((innerSL ℝ q).toLinearMap).smulRight (c • q)) = 1 + c * ‖q‖ ^ 2 := by
  have h := Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Unit)
    (fun i => c * q i) (fun i => q i)
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
  have e : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      ((LinearMap.id : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) +
      ((innerSL ℝ q).toLinearMap).smulRight (c • q)) =
      1 + Matrix.replicateCol Unit (fun i => c * q i) * Matrix.replicateRow Unit (fun i => q i) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    simp [Matrix.one_apply, Matrix.mul_apply, EuclideanSpace.inner_single_right, Pi.single_apply]
    try ring
  rw [e, h, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  congr 1
  simp only [dotProduct]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem stretch {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) :
    ∃ S : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n),
      LinearMap.det S = √(1 + ‖q‖ ^ 2) ∧ ∀ w, ‖S w‖ ^ 2 = ‖w‖ ^ 2 + ⟪q, w⟫_ℝ ^ 2 := by
  have h0 : (0:ℝ) ≤ 1 + ‖q‖ ^ 2 := by positivity
  have hW := Real.sq_sqrt h0
  have hp : 0 ≤ √(1 + ‖q‖ ^ 2) := Real.sqrt_nonneg _
  set W := √(1 + ‖q‖ ^ 2) with hWd
  have hne : 1 + W ≠ 0 := by positivity
  refine ⟨_, (det_rank_one (1 / (1 + W)) q).trans ?_, fun w => ?_⟩
  · have : ‖q‖ ^ 2 = W ^ 2 - 1 := by linarith
    rw [this]; field_simp; ring
  · have e : ((LinearMap.id : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) +
      ((innerSL ℝ q).toLinearMap).smulRight ((1 / (1 + W)) • q)) w =
        w + (⟪q, w⟫_ℝ * (1 / (1 + W))) • q := by simp [smul_smul]
    rw [e, norm_add_sq_real, norm_smul, mul_pow, inner_smul_right, real_inner_comm q w,
      Real.norm_eq_abs, sq_abs]
    have : ‖q‖ ^ 2 = W ^ 2 - 1 := by linarith
    rw [this]; field_simp; ring

theorem image_compare {X Y Z : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] (f : X → Y) (g : X → Z) (A : Set X)
    (K : NNReal) (n : ℕ) (h : ∀ u ∈ A, ∀ v ∈ A, dist (f u) (f v) ≤ K * dist (g u) (g v)) :
    Measure.hausdorffMeasure (n : ℝ) (f '' A) ≤
      (K : ENNReal) ^ n * Measure.hausdorffMeasure (n : ℝ) (g '' A) := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  haveI : Nonempty X := ⟨a⟩
  have h1 : ∀ z ∈ g '' A, Function.invFunOn g A z ∈ A ∧ g (Function.invFunOn g A z) = z :=
    fun z hz => ⟨Function.invFunOn_mem hz, Function.invFunOn_eq hz⟩
  have hL : LipschitzOnWith K (fun z => f (Function.invFunOn g A z)) (g '' A) := by
    refine LipschitzOnWith.of_dist_le_mul fun z hz z' hz' => ?_
    have := h _ (h1 z hz).1 _ (h1 z' hz').1
    rwa [(h1 z hz).2, (h1 z' hz').2] at this
  have h2 := hL.hausdorffMeasure_image_le (d := (n:ℝ)) (by positivity)
  have h3 : f '' A ⊆ (fun z => f (Function.invFunOn g A z)) '' (g '' A) := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨g u, ⟨u, hu, rfl⟩, ?_⟩
    have hz := h1 (g u) ⟨u, hu, rfl⟩
    have := h _ hz.1 _ hu
    rw [hz.2, dist_self, mul_zero] at this
    exact dist_le_zero.1 this
  calc _ ≤ _ := measure_mono h3
    _ ≤ _ := h2
    _ = _ := by rw [ENNReal.rpow_natCast]

theorem local_to_global {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (μ ν : Measure X) (c : ENNReal) (U : Set X)
    (h : ∀ x ∈ U, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ ∀ A ⊆ O, MeasurableSet A → μ A ≤ c * ν A)
    (A : Set X) (hA : A ⊆ U) (hAm : MeasurableSet A) : μ A ≤ c * ν A := by
  choose! O hO hxO hc using h
  obtain ⟨T, hTU, hT, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := U) (f := O) (fun x hx => mem_nhdsWithin_of_mem_nhds ((hO x hx).mem_nhds (hxO x hx)))
  rcases T.eq_empty_or_nonempty with rfl | hne
  · have : A = ∅ := by
      apply Set.eq_empty_of_subset_empty
      intro x hx; simpa using hcov (hA hx)
    simp [this]
  obtain ⟨e, he⟩ := hT.exists_eq_range hne
  have heU : ∀ k, e k ∈ U := fun k => hTU (he ▸ Set.mem_range_self k)
  set D : ℕ → Set X := fun k => A ∩ disjointed (fun k => O (e k)) k with hD
  have hDm : ∀ k, MeasurableSet (D k) := fun k =>
    hAm.inter (MeasurableSet.disjointed (fun k => (hO _ (heU k)).measurableSet) k)
  have hDd : Pairwise (Function.onFun Disjoint D) := fun i j hij =>
    ((disjoint_disjointed _) hij).mono Set.inter_subset_right Set.inter_subset_right
  have hU : A = ⋃ k, D k := by
    rw [hD, ← Set.inter_iUnion, iUnion_disjointed]
    refine (Set.inter_eq_left.2 fun x hx => ?_).symm
    have := hcov (hA hx)
    simp only [he, Set.mem_iUnion, Set.mem_range, exists_prop] at this
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := this
    exact Set.mem_iUnion.2 ⟨k, hk⟩
  rw [hU, measure_iUnion hDd hDm, measure_iUnion hDd hDm, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun k => hc _ (heU k) _
    (Set.inter_subset_right.trans (disjointed_subset _ _)) (hDm k)

theorem le_of_scale (n : ℕ) (a b : ENNReal)
    (h : ∀ K : NNReal, 1 < K → a ≤ (K : ENNReal) ^ (n + 1) * b) : a ≤ b := by
  have h1 : Tendsto (fun K : NNReal => (K : ENNReal) ^ (n + 1) * b) (𝓝[>] 1) (𝓝 (1 * b)) := by
    refine ENNReal.Tendsto.mul_const ?_ (Or.inl one_ne_zero)
    have : Continuous fun K : NNReal => (K : ENNReal) ^ (n + 1) :=
      (ENNReal.continuous_pow _).comp ENNReal.continuous_coe
    have := this.tendsto 1
    simp only [ENNReal.coe_one, one_pow] at this
    exact this.mono_left nhdsWithin_le_nhds
  rw [one_mul] at h1
  exact ge_of_tendsto h1 (eventually_nhdsWithin_of_forall fun K hK => h K hK)

theorem area_meas {n m : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) (hG : Continuous G)
    (hGF : ∀ u ∈ U, G (F u) = u) (J : EuclideanSpace ℝ (Fin n) → ℝ) (hJ : ContinuousOn J U)
    (hJp : ∀ u, 0 < J u) (hFm : MeasurableSet (F '' U))
    (hloc : ∀ u ∈ U, ∃ S : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n),
      ∃ F' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m),
      LinearMap.det S = J u ∧ HasStrictFDerivAt F F' u ∧ (∀ w, ‖w‖ ≤ ‖S w‖) ∧ ∀ w, ‖F' w‖ = ‖S w‖) :
    Measure.map G ((Measure.hausdorffMeasure (n:ℝ)).restrict (F '' U)) =
      ((Measure.hausdorffMeasure (n:ℝ)).restrict U).withDensity (fun u => ENNReal.ofReal (J u)) := by
  haveI := haarH n
  set H : Measure (EuclideanSpace ℝ (Fin n)) := Measure.hausdorffMeasure (n:ℝ) with hH
  have hν : ∀ A ⊆ U, MeasurableSet A →
      Measure.map G ((Measure.hausdorffMeasure (n:ℝ)).restrict (F '' U)) A =
        Measure.hausdorffMeasure (n:ℝ) (F '' A) := by
    intro A hA hAm
    rw [Measure.map_apply hG.measurable hAm, Measure.restrict_apply (hG.measurable hAm)]
    congr 1
    ext y; constructor
    · rintro ⟨h1, u, hu, rfl⟩
      exact ⟨u, by simpa [hGF u hu] using h1, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨by simpa [hGF u (hA hu)] using hu, u, hA hu, rfl⟩
  have hρ : ∀ A ⊆ U, MeasurableSet A →
      (H.restrict U).withDensity (fun u => ENNReal.ofReal (J u)) A =
        ∫⁻ u in A, ENNReal.ofReal (J u) ∂H := by
    intro A hA hAm
    rw [withDensity_apply _ hAm, Measure.restrict_restrict hAm, Set.inter_eq_left.2 hA]
  have key : ∀ K : NNReal, 1 < K → ∀ u ∈ U, ∃ O : Set (EuclideanSpace ℝ (Fin n)), IsOpen O ∧ u ∈ O ∧
      ∀ A ⊆ O, MeasurableSet A →
        (A ⊆ U) ∧ Measure.hausdorffMeasure (n:ℝ) (F '' A) ≤
          (K:ENNReal) ^ (n+1) * ∫⁻ u in A, ENNReal.ofReal (J u) ∂H ∧
        ∫⁻ u in A, ENNReal.ofReal (J u) ∂H ≤
          (K:ENNReal) ^ (n+1) * Measure.hausdorffMeasure (n:ℝ) (F '' A) := by
    intro K hK u hu
    obtain ⟨S, F', hdet, hF', hS1, hS2⟩ := hloc u hu
    have hK' : (1:ℝ) < K := by exact_mod_cast hK
    have hKp : (0:ℝ) < K := by linarith
    have hδ : 0 < ((K:ℝ) - 1) / K := div_pos (by linarith) hKp
    have h1 := hF'.isLittleO.def hδ
    rw [nhds_prod_eq] at h1
    obtain ⟨O1, hO1, hO1'⟩ := (eventually_prod_self_iff
      (r := fun a b => ‖F a - F b - F' (a - b)‖ ≤ ((K:ℝ) - 1) / K * ‖a - b‖)).1 h1
    have hJu := hJp u
    have h2 : ∀ᶠ v in 𝓝 u, J v < K * J u ∧ J u < K * J v := by
      have hc : ContinuousAt J u := hJ.continuousAt (hU.mem_nhds hu)
      refine (hc.eventually_lt continuousAt_const (by nlinarith)).and
        (continuousAt_const.eventually_lt (continuousAt_const.mul hc) (by nlinarith))
    obtain ⟨O, hOs, hOo, huO⟩ := mem_nhds_iff.1 (inter_mem (inter_mem hO1 h2) (hU.mem_nhds hu))
    refine ⟨O, hOo, huO, fun A hA hAm => ⟨fun x hx => (hOs (hA hx)).2, ?_⟩⟩
    have hd : ∀ x ∈ A, ∀ y ∈ A, ‖F x - F y - F' (x - y)‖ ≤ ((K:ℝ) - 1) / K * ‖S (x - y)‖ := by
      intro x hx y hy
      refine (hO1' x (hOs (hA hx)).1.1 y (hOs (hA hy)).1.1).trans ?_
      exact mul_le_mul_of_nonneg_left (hS1 _) hδ.le
    have e1 : ((K:ℝ) - 1) / K = 1 - 1 / K := by field_simp
    have e2 : (K:ℝ) * (1 / K) = 1 := by field_simp
    have e3 : 0 < 1 / (K:ℝ) := by positivity
    have c1 := image_compare F S A K n (fun x hx y hy => by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      have a := hd x hx y hy
      have b := norm_add_le (F x - F y - F' (x - y)) (F' (x - y))
      rw [sub_add_cancel, hS2] at b
      have h0 := norm_nonneg (S (x - y))
      have : 1 + ((K:ℝ) - 1) / K ≤ K := by rw [e1]; nlinarith
      nlinarith)
    have c2 := image_compare S F A K n (fun x hx y hy => by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      have a := hd x hx y hy
      have b := norm_sub_norm_le (F' (x - y)) (F x - F y)
      rw [norm_sub_rev (F' (x - y)) (F x - F y), hS2] at b
      have h0 := norm_nonneg (S (x - y))
      rw [e1] at a
      have : (1 / (K:ℝ)) * ‖S (x - y)‖ ≤ ‖F x - F y‖ := by linarith
      calc ‖S (x - y)‖ = K * ((1 / (K:ℝ)) * ‖S (x - y)‖) := by rw [← mul_assoc, e2, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left this hKp.le)
    have hSA : Measure.hausdorffMeasure (n:ℝ) (S '' A) = ENNReal.ofReal (J u) * H A := by
      rw [← hH, Measure.addHaar_image_linearMap, hdet, abs_of_pos hJu]
    rw [hSA] at c1 c2
    have hKK : ENNReal.ofReal (K:ℝ) = (K:ENNReal) := ENNReal.ofReal_coe_nnreal
    have d1 : ENNReal.ofReal (J u) * H A ≤ K * ∫⁻ v in A, ENNReal.ofReal (J v) ∂H := by
      rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top, ← setLIntegral_const]
      refine setLIntegral_mono' hAm fun v hv => ?_
      rw [← hKK, ← ENNReal.ofReal_mul hKp.le]
      exact ENNReal.ofReal_le_ofReal (hOs (hA hv)).1.2.2.le
    have d2 : ∫⁻ v in A, ENNReal.ofReal (J v) ∂H ≤ K * (ENNReal.ofReal (J u) * H A) := by
      rw [← mul_assoc, ← setLIntegral_const]
      refine setLIntegral_mono' hAm fun v hv => ?_
      rw [← hKK, ← ENNReal.ofReal_mul hKp.le]
      exact ENNReal.ofReal_le_ofReal (hOs (hA hv)).1.2.1.le
    constructor
    · calc _ ≤ _ := c1
        _ ≤ (K:ENNReal) ^ n * (K * ∫⁻ v in A, ENNReal.ofReal (J v) ∂H) := by gcongr
        _ = _ := by rw [pow_succ, mul_assoc]
    · calc _ ≤ _ := d2
        _ ≤ (K:ENNReal) * ((K:ENNReal) ^ n * Measure.hausdorffMeasure (n:ℝ) (F '' A)) := by gcongr
        _ = _ := by rw [pow_succ, ← mul_assoc, mul_comm (K:ENNReal)]
  have main : ∀ A ⊆ U, MeasurableSet A →
      Measure.map G ((Measure.hausdorffMeasure (n:ℝ)).restrict (F '' U)) A =
      (H.restrict U).withDensity (fun u => ENNReal.ofReal (J u)) A := by
    intro A hA hAm
    apply le_antisymm
    · refine le_of_scale n _ _ fun K hK => local_to_global _ _ _ U (fun x hx => ?_) A hA hAm
      obtain ⟨O, h1, h2, h3⟩ := key K hK x hx
      refine ⟨O, h1, h2, fun B hB hBm => ?_⟩
      obtain ⟨a, b, c⟩ := h3 B hB hBm
      rw [hν B a hBm, hρ B a hBm]; exact b
    · refine le_of_scale n _ _ fun K hK => local_to_global _ _ _ U (fun x hx => ?_) A hA hAm
      obtain ⟨O, h1, h2, h3⟩ := key K hK x hx
      refine ⟨O, h1, h2, fun B hB hBm => ?_⟩
      obtain ⟨a, b, c⟩ := h3 B hB hBm
      rw [hν B a hBm, hρ B a hBm]; exact c
  ext A hAm
  have hUm := hU.measurableSet
  rw [← measure_inter_add_sdiff A hUm,
    ← measure_inter_add_sdiff (μ := (H.restrict U).withDensity _) A hUm,
    main _ Set.inter_subset_right (hAm.inter hUm)]
  congr 1
  have z1 : Measure.map G ((Measure.hausdorffMeasure (n:ℝ)).restrict (F '' U)) (A \ U) = 0 := by
    rw [Measure.map_apply hG.measurable (hAm.diff hUm),
      Measure.restrict_apply (hG.measurable (hAm.diff hUm))]
    convert measure_empty (μ := (Measure.hausdorffMeasure (n:ℝ) : Measure (EuclideanSpace ℝ (Fin m))))
    apply Set.eq_empty_of_subset_empty
    rintro y ⟨h1, u, hu, rfl⟩
    exact h1.2 (by simpa [hGF u hu] using hu)
  have z2 : (H.restrict U).withDensity (fun u => ENNReal.ofReal (J u)) (A \ U) = 0 := by
    rw [withDensity_apply _ (hAm.diff hUm), Measure.restrict_restrict (hAm.diff hUm)]
    simp
  rw [z1, z2]

theorem area_int {n m : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hF : ContinuousOn F U)
    (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) (hG : Continuous G)
    (hGF : ∀ u ∈ U, G (F u) = u) (J : EuclideanSpace ℝ (Fin n) → ℝ) (hJ : ContinuousOn J U)
    (hJp : ∀ u, 0 < J u) (hFm : MeasurableSet (F '' U))
    (hloc : ∀ u ∈ U, ∃ S : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n),
      ∃ F' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m),
      LinearMap.det S = J u ∧ HasStrictFDerivAt F F' u ∧ (∀ w, ‖w‖ ≤ ‖S w‖) ∧ ∀ w, ‖F' w‖ = ‖S w‖)
    (g : EuclideanSpace ℝ (Fin m) → ℝ) (hg : ContinuousOn g (F '' U)) :
    ∫ x in F '' U, g x ∂(Measure.hausdorffMeasure (n:ℝ)) =
      ∫ u in U, J u * g (F u) ∂(Measure.hausdorffMeasure (n:ℝ)) := by
  have h := area_meas U hU F G hG hGF J hJ hJp hFm hloc
  have hc : ContinuousOn (fun u => g (F u)) U := hg.comp hF (Set.mapsTo_image F U)
  have h1 : ∫ x in F '' U, g x ∂(Measure.hausdorffMeasure (n:ℝ)) =
      ∫ x in F '' U, (fun u => g (F u)) (G x) ∂(Measure.hausdorffMeasure (n:ℝ)) := by
    refine setIntegral_congr_fun hFm ?_
    rintro _ ⟨u, hu, rfl⟩
    simp only [hGF u hu]
  have hme : AEStronglyMeasurable (fun u => g (F u)) ((Measure.hausdorffMeasure (n:ℝ)).restrict U) :=
    hc.aestronglyMeasurable hU.measurableSet
  rw [h1, ← integral_map (μ := (Measure.hausdorffMeasure (n:ℝ)).restrict (F '' U)) (φ := G)
    hG.measurable.aemeasurable (f := fun u => g (F u)) (by
      rw [h]; exact hme.mono_ac (withDensity_absolutelyContinuous _ _)), h,
    integral_withDensity_eq_integral_toReal_smul₀
      ((hJ.aemeasurable hU.measurableSet).ennreal_ofReal) (by simp)]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp [ENNReal.toReal_ofReal (hJp u).le]

theorem normal_exists {n : ℕ} (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n+1)))
    (hL : ∀ w, ‖L w‖ = ‖w‖) :
    ∃ (ν : EuclideanSpace ℝ (Fin (n+1)))
      (P : EuclideanSpace ℝ (Fin (n+1)) →L[ℝ] EuclideanSpace ℝ (Fin n)),
      ‖ν‖ = 1 ∧ (∀ w, ⟪ν, L w⟫_ℝ = 0) ∧ (∀ w, P (L w) = w) ∧ (∀ x w, ⟪P x, w⟫_ℝ = ⟪x, L w⟫_ℝ) ∧
      (∀ x, L (P x) + ⟪ν, x⟫_ℝ • ν = x) ∧ ∀ x, ‖P x‖ ≤ ‖x‖ := by
  have hin : ∀ v w, ⟪L v, L w⟫_ℝ = ⟪v, w⟫_ℝ := by
    intro v w
    exact (LinearIsometry.inner_map_map (⟨L.toLinearMap, hL⟩ :
      EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n+1))) v w)
  have hinj : Function.Injective L.toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    have := hL w
    rw [show L w = 0 from hw, norm_zero] at this
    exact norm_eq_zero.1 this.symm
  set P := ContinuousLinearMap.adjoint L with hP
  have hPi : ∀ x w, ⟪P x, w⟫_ℝ = ⟪x, L w⟫_ℝ := fun x w => ContinuousLinearMap.adjoint_inner_left L w x
  have hPL : ∀ w, P (L w) = w := fun w => ext_inner_right ℝ fun v => by rw [hPi, hin]
  have hr : Module.finrank ℝ (LinearMap.range L.toLinearMap) = n := by
    rw [LinearMap.finrank_range_of_inj hinj]; simp
  have hK : Module.finrank ℝ (LinearMap.range L.toLinearMap)ᗮ = 1 := by
    have := Submodule.finrank_add_finrank_orthogonal (LinearMap.range L.toLinearMap)
    rw [hr] at this; simp at this; exact this
  obtain ⟨⟨v, hvK⟩, hv0, hv⟩ := finrank_eq_one_iff'.1 hK
  have hv0' : v ≠ 0 := fun h => hv0 (by simpa using h)
  have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv0'
  have hνL : ∀ w, ⟪v, L w⟫_ℝ = 0 := fun w =>
    (Submodule.mem_orthogonal' _ _).1 hvK _ ⟨w, rfl⟩
  have hn1 : ‖(‖v‖⁻¹ • v)‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn]
  have hνL' : ∀ w, ⟪‖v‖⁻¹ • v, L w⟫_ℝ = 0 := fun w => by rw [real_inner_smul_left, hνL, mul_zero]
  have hdec : ∀ x, L (P x) + ⟪‖v‖⁻¹ • v, x⟫_ℝ • (‖v‖⁻¹ • v) = x := by
    intro x
    have hm : x - L (P x) ∈ (LinearMap.range L.toLinearMap)ᗮ := by
      rw [Submodule.mem_orthogonal']
      rintro _ ⟨w, rfl⟩
      change ⟪x - L (P x), L w⟫_ℝ = 0
      rw [inner_sub_left, hin, hPi, sub_self]
    obtain ⟨c, hc⟩ := hv ⟨_, hm⟩
    have hc' : c • v = x - L (P x) := congrArg Subtype.val hc
    have hx : x = L (P x) + c • v := by rw [hc']; abel
    have : ⟪‖v‖⁻¹ • v, x⟫_ℝ = c * ‖v‖ := by
      rw [hx, inner_add_right, hνL', zero_add, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      field_simp
    rw [this, smul_smul]
    have e : c * ‖v‖ * ‖v‖⁻¹ = c := by field_simp
    rw [e, hc']; abel
  refine ⟨‖v‖⁻¹ • v, P, hn1, hνL', hPL, hPi, hdec, fun x => ?_⟩
  have h1 : ‖P x‖ ^ 2 ≤ ‖x‖ * ‖P x‖ := by
    rw [← real_inner_self_eq_norm_sq, hPi]
    exact (real_inner_le_norm _ _).trans (by rw [hL])
  by_contra h
  have h0 := norm_nonneg x
  have h2 : ‖x‖ < ‖P x‖ := not_le.1 h
  nlinarith

theorem patch_nhds {n m : ℕ} {M : Set (EuclideanSpace ℝ (Fin m))} {x : EuclideanSpace ℝ (Fin m)}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hf0 : f 0 = x) (h0 : 0 ∈ U) (he : Topology.IsEmbedding (U.domRestrict f))
    (hn : f '' U ∈ 𝓝[M] x) (W : Set (EuclideanSpace ℝ (Fin n))) (hW : W ∈ 𝓝 0) :
    f '' (U ∩ W) ∈ 𝓝[M] x := by
  have h1 := he.map_nhds_eq ⟨0, h0⟩
  have hr : Set.range (U.domRestrict f) = f '' U := by
    ext y; constructor
    · rintro ⟨⟨u, hu⟩, rfl⟩; exact ⟨u, hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨⟨u, hu⟩, rfl⟩
  have h2 : f '' (U ∩ W) ∈ 𝓝[Set.range (U.domRestrict f)] (U.domRestrict f ⟨0, h0⟩) := by
    rw [← h1]
    have : (Subtype.val ⁻¹' W : Set U) ∈ 𝓝 (⟨0, h0⟩ : U) :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds hW
    refine mem_map.2 (mem_of_superset this ?_)
    rintro ⟨u, hu⟩ huW
    exact ⟨u, ⟨hu, huW⟩, rfl⟩
  rw [hr] at h2
  have h3 : U.domRestrict f ⟨0, h0⟩ = x := hf0
  rw [h3] at h2
  exact (nhdsWithin_le_iff.2 hn) h2

theorem graph_exists {n : ℕ} {M : Set (EuclideanSpace ℝ (Fin (n+1)))}
    {x : EuclideanSpace ℝ (Fin (n+1))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n+1))} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hf0 : f 0 = x) (hL : ∀ w, ‖fderiv ℝ f 0 w‖ = ‖w‖) (hU : IsOpen U)
    (h0 : 0 ∈ U) (hf : ContDiffOn ℝ ∞ f U) (he : Topology.IsEmbedding (U.domRestrict f))
    (hM : f '' U ⊆ M) (hn : f '' U ∈ 𝓝[M] x) :
    ∃ (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n+1)))
      (ν : EuclideanSpace ℝ (Fin (n+1)))
      (P : EuclideanSpace ℝ (Fin (n+1)) →L[ℝ] EuclideanSpace ℝ (Fin n))
      (h : EuclideanSpace ℝ (Fin n) → ℝ) (V : Set (EuclideanSpace ℝ (Fin n)))
      (O : Set (EuclideanSpace ℝ (Fin (n+1)))),
      (∀ w, ‖L w‖ = ‖w‖) ∧
      ‖ν‖ = 1 ∧ (∀ w, ⟪ν, L w⟫_ℝ = 0) ∧ (∀ w, P (L w) = w) ∧ (∀ x w, ⟪P x, w⟫_ℝ = ⟪x, L w⟫_ℝ) ∧
      (∀ x, L (P x) + ⟪ν, x⟫_ℝ • ν = x) ∧
      IsOpen V ∧ IsOpen O ∧ x ∈ O ∧ ContDiffOn ℝ 2 h V ∧
      (∀ u ∈ V, x + L u + h u • ν ∈ M ∩ O) ∧
      ∀ y ∈ M ∩ O, P (y - x) ∈ V ∧ x + L (P (y - x)) + h (P (y - x)) • ν = y := by
  obtain ⟨ν, P, h1, h2, h3, h4, h5, h6⟩ := normal_exists (fderiv ℝ f 0) hL
  set L := fderiv ℝ f 0 with hLd
  have hfa : ContDiffAt ℝ 2 f 0 := (hf.contDiffAt (hU.mem_nhds h0)).of_le
    (WithTop.coe_le_coe.2 (le_top : (2:ℕ∞) ≤ ⊤))
  have hfd : HasFDerivAt f L 0 := (hfa.differentiableAt (by norm_num)).hasFDerivAt
  set φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z => P (f z - x) with hφ
  have hφc : ContDiffAt ℝ 2 φ 0 := P.contDiff.contDiffAt.comp 0 (hfa.sub contDiffAt_const)
  have hφd : HasFDerivAt φ ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)) :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) 0 := by
    exact (P.hasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin n)) (hfd.sub_const x)).congr_fderiv
      (ContinuousLinearMap.ext fun w => h3 w)
  have hφ0 : φ 0 = 0 := by simp [hφ, hf0]
  have hst := hφc.hasStrictFDerivAt' hφd (by norm_num)
  set ψ := hst.localInverse φ _ 0 with hψ
  have hψc : ContDiffAt ℝ 2 ψ 0 := by
    have := hφc.to_localInverse hφd (by norm_num)
    rw [hφ0] at this; exact this
  have hr : ∀ᶠ u in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), φ (ψ u) = u := by
    have := hst.eventually_right_inverse
    rw [hφ0] at this; exact this
  have hl : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), ψ (φ z) = z := hst.eventually_left_inverse
  have hψ0 : ψ 0 = 0 := by have := hl.self_of_nhds; rwa [hφ0] at this
  set h : EuclideanSpace ℝ (Fin n) → ℝ := fun u => ⟪ν, f (ψ u) - x⟫_ℝ with hh
  have hhc : ContDiffAt ℝ 2 h 0 := by
    have a : ContDiffAt ℝ 2 (fun u => f (ψ u)) 0 :=
      ContDiffAt.comp 0 (by rw [hψ0]; exact hfa) hψc
    exact contDiffAt_const.inner ℝ (a.sub contDiffAt_const)
  have ev1 := (hhc.eventually (by simp)).and (hr.and
    (hψc.continuousAt.eventually (by rw [hψ0]; exact hU.mem_nhds h0)))
  obtain ⟨ρ1, hρ1, hb1⟩ := Metric.eventually_nhds_iff.1 ev1
  have hFf : ∀ u, φ (ψ u) = u → x + L u + h u • ν = f (ψ u) := by
    intro u hu
    have := h5 (f (ψ u) - x)
    rw [show P (f (ψ u) - x) = u from hu] at this
    rw [add_assoc, this]; abel
  have ev2 : {y | x + L (P (y - x)) + h (P (y - x)) • ν = y} ∈ 𝓝[M] x := by
    refine mem_of_superset (patch_nhds hf0 h0 he hn _ hl) ?_
    rintro _ ⟨z, ⟨hzU, hz⟩, rfl⟩
    have hz' : ψ (φ z) = z := hz
    have := hFf (φ z) (by rw [hz'])
    rw [hz'] at this
    exact this
  obtain ⟨ρ2, hρ2, hb2⟩ := Metric.mem_nhdsWithin_iff.1 ev2
  have hhO : ContDiffOn ℝ 2 h (Metric.ball 0 ρ1) := fun u hu => (hb1 hu).1.contDiffWithinAt
  have hFc : ContinuousOn (fun u => x + L u + h u • ν) (Metric.ball 0 ρ1) :=
    ((continuous_const.add L.continuous).continuousOn).add
      (hhO.continuousOn.smul continuousOn_const)
  refine ⟨L, ν, P, h, Metric.ball 0 ρ1 ∩ (fun u => x + L u + h u • ν) ⁻¹' (Metric.ball x (min ρ1 ρ2)),
    Metric.ball x (min ρ1 ρ2), hL, h1, h2, h3, h4, h5,
    hFc.isOpen_inter_preimage Metric.isOpen_ball Metric.isOpen_ball, Metric.isOpen_ball,
    Metric.mem_ball_self (lt_min hρ1 hρ2), hhO.mono Set.inter_subset_left, ?_, ?_⟩
  · rintro u ⟨hu1, hu2⟩
    refine ⟨?_, hu2⟩
    rw [hFf u (hb1 hu1).2.1]
    exact hM ⟨_, (hb1 hu1).2.2, rfl⟩
  · rintro y ⟨hyM, hyO⟩
    have e := hb2 ⟨Metric.ball_subset_ball (min_le_right _ _) hyO, hyM⟩
    have e' : x + L (P (y - x)) + h (P (y - x)) • ν = y := e
    refine ⟨⟨?_, ?_⟩, e'⟩
    · rw [mem_ball_zero_iff]
      refine (h6 _).trans_lt ?_
      rw [← dist_eq_norm]
      exact (Metric.mem_ball.1 hyO).trans_le (min_le_left _ _)
    · change x + L (P (y - x)) + h (P (y - x)) • ν ∈ Metric.ball x (min ρ1 ρ2)
      rw [e']; exact hyO

theorem taylor2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : E → ℝ)
    (hg : ContDiffAt ℝ 2 g 0) (h0 : g 0 = 0) (h1 : fderiv ℝ g 0 = 0) :
    (fun z => g z - (1/2) * fderiv ℝ (fderiv ℝ g) 0 z z) =o[𝓝 0] fun z => ‖z‖ ^ 2 := by
  set B := fderiv ℝ (fderiv ℝ g) 0 with hB
  have hsym : ∀ v w, B v w = B w v := fun v w => (hg.isSymmSndFDerivAt (by simp)) v w
  have hd : HasFDerivAt (fderiv ℝ g) B 0 :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hev : ∀ᶠ z in 𝓝 (0:E), DifferentiableAt ℝ g z :=
    (hg.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have h2 := hd.isLittleO.def hc
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff.1 (hev.and h2)
  refine Metric.eventually_nhds_iff.2 ⟨ρ, hρ, fun z hz => ?_⟩
  have hz' : ‖z‖ < ρ := by simpa using hz
  have hder : ∀ y ∈ Metric.closedBall (0:E) ‖z‖,
      HasFDerivWithinAt (fun z => g z - (1/2) * B z z) (fderiv ℝ g y - B y)
        (Metric.closedBall (0:E) ‖z‖) y := by
    intro y hy
    have hy' : dist y 0 < ρ := (Metric.mem_closedBall.1 hy).trans_lt hz'
    have a := (hb hy').1.hasFDerivAt
    have b : HasFDerivAt (fun z => B z z) (B y + B.flip y) y := by
      exact ((B.hasFDerivAt (x := y)).clm_apply (hasFDerivAt_id y)).congr_fderiv
        (ContinuousLinearMap.ext fun w => by simp)
    refine HasFDerivAt.hasFDerivWithinAt ((a.sub (b.const_mul (1/2))).congr_fderiv
      (ContinuousLinearMap.ext fun w => ?_))
    simp [hsym w y]
    try ring
  have hbd : ∀ y ∈ Metric.closedBall (0:E) ‖z‖, ‖fderiv ℝ g y - B y‖ ≤ c * ‖z‖ := by
    intro y hy
    have hy' : dist y 0 < ρ := (Metric.mem_closedBall.1 hy).trans_lt hz'
    have := (hb hy').2
    rw [h1, sub_zero, sub_zero] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hc.le)
    simpa using hy
  have := (convex_closedBall (0:E) ‖z‖).norm_image_sub_le_of_norm_hasFDerivWithin_le hder hbd
    (Metric.mem_closedBall_self (norm_nonneg _)) (by simp : z ∈ _)
  simp only [h0, map_zero, sub_zero, mul_zero] at this
  rw [norm_pow, norm_norm, pow_two, ← mul_assoc]
  exact this

theorem curve_lemma {n : ℕ} {M : Set (EuclideanSpace ℝ (Fin (n+1)))}
    {x : EuclideanSpace ℝ (Fin (n+1))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n+1))} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hf0 : f 0 = x) (hU : IsOpen U)
    (h0 : 0 ∈ U) (hf : ContDiffOn ℝ ∞ f U) (he : Topology.IsEmbedding (U.domRestrict f))
    (hn : f '' U ∈ 𝓝[M] x)
    (N : EuclideanSpace ℝ (Fin (n+1))) (P : EuclideanSpace ℝ (Fin (n+1)) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hN : ∀ w, ⟪N, fderiv ℝ f 0 w⟫_ℝ = 0) (hP : ∀ w, P (fderiv ℝ f 0 w) = w)
    (c : ℝ → EuclideanSpace ℝ (Fin (n+1))) (c' : EuclideanSpace ℝ (Fin (n+1)))
    (hc0 : c 0 = x) (hcM : ∀ᶠ t in 𝓝 0, c t ∈ M) (hc : HasDerivAt c c' 0) :
    ⟪N, c'⟫_ℝ = 0 ∧ ∀ κ : ℝ, Tendsto (fun t : ℝ => (t⁻¹) ^ 2 * ⟪N, c t - x⟫_ℝ) (𝓝[≠] 0) (𝓝 κ) →
      κ = (1/2) * ⟪N, fderiv ℝ (fderiv ℝ f) 0 (P c') (P c')⟫_ℝ := by
  classical
  have hfa : ContDiffAt ℝ 2 f 0 := (hf.contDiffAt (hU.mem_nhds h0)).of_le
    (WithTop.coe_le_coe.2 (le_top : (2:ℕ∞) ≤ ⊤))
  have hfd : HasFDerivAt f (fderiv ℝ f 0) 0 := (hfa.differentiableAt (by norm_num)).hasFDerivAt
  set L := fderiv ℝ f 0 with hL
  have hct : Tendsto c (𝓝 0) (𝓝[M] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hcM⟩
    have := hc.continuousAt.tendsto; rwa [hc0] at this
  set z : ℝ → EuclideanSpace ℝ (Fin n) := fun t =>
    if h : ∃ u ∈ U, f u = c t then h.choose else 0 with hz
  have hinj : ∀ u ∈ U, ∀ v ∈ U, f u = f v → u = v := fun u hu v hv huv =>
    congrArg Subtype.val (he.injective (a₁ := ⟨u, hu⟩) (a₂ := ⟨v, hv⟩) huv)
  have hzp : ∀ t, (∃ u ∈ U, f u = c t) → z t ∈ U ∧ f (z t) = c t := by
    intro t ht
    simp only [hz, dif_pos ht]; exact ht.choose_spec
  have hz0 : Tendsto z (𝓝 0) (𝓝 0) := by
    intro W hW
    change ∀ᶠ t in 𝓝 0, z t ∈ W
    filter_upwards [hct.eventually (patch_nhds hf0 h0 he hn W hW)] with t ht
    obtain ⟨u, ⟨huU, huW⟩, hu⟩ := ht
    have := hzp t ⟨u, huU, hu⟩
    have e := hinj _ this.1 _ huU (this.2.trans hu.symm)
    rwa [e]
  have hzf : ∀ᶠ t in 𝓝 0, f (z t) = c t := by
    filter_upwards [hct hn] with t ht
    exact (hzp t ht).2
  have r1 : (fun u => f u - x - L u) =o[𝓝 0] fun u => u := by
    have := hfd.isLittleO
    simpa [hf0] using this
  have r2 : (fun t => f (z t) - x - L (z t)) =o[𝓝 0] z := r1.comp_tendsto hz0
  have r3 : (fun t => P (f (z t) - x - L (z t))) =o[𝓝 0] z :=
    (P.isBigO_comp _ _).trans_isLittleO r2
  have r4 : (fun t => c t - x) =O[𝓝 0] fun t : ℝ => t := by
    have := hc.differentiableAt.isBigO_sub
    simpa [hc0] using this
  have r5 : z =O[𝓝 0] fun t : ℝ => t := by
    refine r3.right_isBigO_add.trans ?_
    refine ((P.isBigO_comp _ _).trans r4).congr' ?_ EventuallyEq.rfl
    filter_upwards [hzf] with t ht
    simp only [ht, map_sub, hP]; abel
  have r6 : (fun t => c t - x - L (z t)) =o[𝓝 0] fun t : ℝ => t := by
    refine (r2.trans_isBigO r5).congr' ?_ EventuallyEq.rfl
    filter_upwards [hzf] with t ht
    rw [ht]
  have r7 : Tendsto (fun t : ℝ => t⁻¹ • (c t - x - L (z t))) (𝓝[≠] 0) (𝓝 0) := by
    have := (r6.mono (nhdsWithin_le_nhds (s := {0}ᶜ))).tendsto_inv_smul_nhds_zero
    exact this
  have r8 : Tendsto (fun t : ℝ => t⁻¹ • (c t - x)) (𝓝[≠] 0) (𝓝 c') := by
    have := hasDerivAt_iff_tendsto_slope_zero.1 hc
    simpa [hc0] using this
  have r9 : Tendsto (fun t : ℝ => t⁻¹ • z t) (𝓝[≠] 0) (𝓝 (P c')) := by
    have := (P.continuous.tendsto _).comp (r8.sub r7)
    rw [sub_zero] at this
    refine this.congr fun t => ?_
    simp only [Function.comp, ← smul_sub, map_smul]
    congr 1
    rw [sub_sub_cancel, hP]
  constructor
  · have a := (((innerSL ℝ N).continuous.tendsto _).comp r8)
    have b := (((innerSL ℝ N).continuous.tendsto _).comp r7)
    have e : ((innerSL ℝ N) ∘ fun t : ℝ => t⁻¹ • (c t - x)) =
        ((innerSL ℝ N) ∘ fun t : ℝ => t⁻¹ • (c t - x - L (z t))) := by
      funext t
      simp only [Function.comp, map_smul, map_sub]
      rw [show (innerSL ℝ N) (L (z t)) = 0 from hN _, sub_zero]
    rw [e] at a
    have := tendsto_nhds_unique a b
    simpa using this
  · intro κ hκ
    set g : EuclideanSpace ℝ (Fin n) → ℝ := fun u => (innerSL ℝ N) (f u - x) with hg
    have hgc : ContDiffAt ℝ 2 g 0 :=
      (innerSL ℝ N).contDiff.contDiffAt.comp 0 (hfa.sub contDiffAt_const)
    have hev : ∀ᶠ u in 𝓝 0, fderiv ℝ g u = (innerSL ℝ N).comp (fderiv ℝ f u) := by
      filter_upwards [hfa.eventually (by simp)] with u hu
      exact ((innerSL ℝ N).hasFDerivAt.comp u
        ((hu.differentiableAt (by norm_num)).hasFDerivAt.sub_const x)).fderiv
    have hg1 : fderiv ℝ g 0 = 0 := by
      rw [hev.self_of_nhds]; ext1 w; exact hN w
    have hfd2 : DifferentiableAt ℝ (fderiv ℝ f) 0 :=
      (hfa.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hg2 : ∀ v w, fderiv ℝ (fderiv ℝ g) 0 v w = ⟪N, fderiv ℝ (fderiv ℝ f) 0 v w⟫_ℝ := by
      intro v w
      rw [Filter.EventuallyEq.fderiv_eq hev]
      have := ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin (n+1))) ℝ
        (innerSL ℝ N)).hasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin n)) hfd2.hasFDerivAt).fderiv
      have e : (fun u => (innerSL ℝ N).comp (fderiv ℝ f u)) =
        (⇑(ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin (n+1))) ℝ
        (innerSL ℝ N)) ∘ fderiv ℝ f) := rfl
      rw [e, this]; rfl
    have t1 := (taylor2 g hgc (by simp [hg, hf0]) hg1).comp_tendsto hz0
    have t2 : (fun t => g (z t) - (1/2) * fderiv ℝ (fderiv ℝ g) 0 (z t) (z t)) =o[𝓝 0]
        fun t : ℝ => t ^ 2 := t1.trans_isBigO (r5.norm_left.pow 2)
    have t3 := (t2.mono (nhdsWithin_le_nhds (s := {0}ᶜ))).tendsto_inv_smul_nhds_zero
    have t4 : Tendsto (fun t : ℝ => (1/2) * fderiv ℝ (fderiv ℝ g) 0 (t⁻¹ • z t) (t⁻¹ • z t)) (𝓝[≠] 0)
        (𝓝 ((1/2) * fderiv ℝ (fderiv ℝ g) 0 (P c') (P c'))) := by
      refine Tendsto.const_mul _ ?_
      have hcont : Continuous fun v => fderiv ℝ (fderiv ℝ g) 0 v v := by fun_prop
      exact (hcont.tendsto _).comp r9
    have t5 := t3.add t4
    rw [zero_add, hg2] at t5
    refine tendsto_nhds_unique hκ (t5.congr' ?_)
    filter_upwards [nhdsWithin_le_nhds hzf] with t ht
    have : g (z t) = ⟪N, c t - x⟫_ℝ := by simp [hg, ht]
    simp only [this, map_smul, smul_apply, smul_eq_mul]
    ring

theorem sum_coord {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ∑ i, φ (EuclideanSpace.single i 1) * ⟪v, EuclideanSpace.single i (1:ℝ)⟫_ℝ = φ v := by
  conv_rhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [EuclideanSpace.inner_single_right, mul_comm]

theorem trace_basis {n : ℕ} (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    ∑ i, B (b i) (b i) = ∑ i, B (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
  set T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ∑ j, (B.flip (EuclideanSpace.single j 1)).smulRight (EuclideanSpace.single j (1:ℝ)) with hT
  have hTi : ∀ v, ⟪v, T v⟫_ℝ = B v v := by
    intro v
    have h1 : T v = ∑ j, B v (EuclideanSpace.single j 1) • EuclideanSpace.single j (1:ℝ) := by
      simp [hT, sum_apply]
    rw [h1, inner_sum, ← sum_coord (B v) v]
    exact Finset.sum_congr rfl fun j _ => real_inner_smul_right _ _ _
  have h1 := LinearMap.trace_eq_sum_inner T.toLinearMap b
  have h2 := LinearMap.trace_eq_sum_inner T.toLinearMap (EuclideanSpace.basisFun (Fin n) ℝ)
  have h3 : ∑ i, ⟪b i, T (b i)⟫_ℝ = ∑ i, ⟪EuclideanSpace.basisFun (Fin n) ℝ i,
    T (EuclideanSpace.basisFun (Fin n) ℝ i)⟫_ℝ := h1.symm.trans h2
  simp only [hTi, EuclideanSpace.basisFun_apply] at h3
  exact h3

theorem trace_alg {n : ℕ} (A B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (hA : ∀ v w, A v w = A w v)
    (R : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (q : EuclideanSpace ℝ (Fin n))
    (β : ℝ) (hβ : β ≠ 0) (hR : ∀ w, ‖R w‖ ^ 2 = ‖w‖ ^ 2 + ⟪q, w⟫_ℝ ^ 2)
    (hB : ∑ i, B (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = 0)
    (hAB : ∀ w, β * A w w = B (R w) (R w)) :
    (1 + ‖q‖ ^ 2) * ∑ i, A (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = A q q := by
  have h0 : (0:ℝ) < 1 + ‖q‖ ^ 2 := by positivity
  have hW := Real.sq_sqrt h0.le
  have hp : 0 < √(1 + ‖q‖ ^ 2) := Real.sqrt_pos.2 h0
  set W := √(1 + ‖q‖ ^ 2) with hWd
  have hq : ‖q‖ ^ 2 = W ^ 2 - 1 := by linarith
  have hne : 1 + W ≠ 0 := by positivity
  set κ := 1 / (W * (1 + W)) with hκ
  set T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearMap.id ℝ _ - κ • (innerSL ℝ q).smulRight q with hT
  have hTa : ∀ w, T w = w - (κ * ⟪q, w⟫_ℝ) • q := by intro w; simp [hT, smul_smul]
  have hn : ∀ w, ‖(R.comp T).toLinearMap w‖ = ‖w‖ := by
    intro w
    have : ‖R (T w)‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [hR, hTa, norm_sub_sq_real, norm_smul, mul_pow, inner_sub_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm q w,
        Real.norm_eq_abs, sq_abs, hq, hκ]
      field_simp
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
  let I : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := ⟨(R.comp T).toLinearMap, hn⟩
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).map (I.toLinearIsometryEquiv rfl)
  have hb : ∀ i, b i = R (T (EuclideanSpace.single i 1)) := by
    intro i
    simp only [b, OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply]
    rfl
  have h1 := trace_basis B b
  rw [hB] at h1
  simp only [hb, ← hAB, ← Finset.mul_sum] at h1
  have h2 := (mul_eq_zero.1 h1).resolve_left hβ
  have h3 : ∀ i : Fin n, A (T (EuclideanSpace.single i 1)) (T (EuclideanSpace.single i 1)) =
      A (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)
      - 2 * κ * (A q (EuclideanSpace.single i 1) * ⟪q, EuclideanSpace.single i (1:ℝ)⟫_ℝ)
      + κ ^ 2 * A q q * ((innerSL ℝ q) (EuclideanSpace.single i 1) * ⟪q, EuclideanSpace.single i (1:ℝ)⟫_ℝ) := by
    intro i
    rw [hTa]
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]
    rw [hA (EuclideanSpace.single i 1) q]
    ring
  simp only [h3, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_coord] at h2
  rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, hq] at h2
  have h4 : ∑ i, A (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) =
      (2 * κ - κ ^ 2 * (W ^ 2 - 1)) * A q q := by linarith
  rw [h4, hq, hκ]
  field_simp
  ring

/-- pointwise data -/
def Good {n : ℕ} (M : Set (EuclideanSpace ℝ (Fin (n+1)))) (x N : EuclideanSpace ℝ (Fin (n+1))) : Prop :=
  ∃ (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n+1))) (U : Set (EuclideanSpace ℝ (Fin n)))
    (P : EuclideanSpace ℝ (Fin (n+1)) →L[ℝ] EuclideanSpace ℝ (Fin n)),
    f 0 = x ∧ IsOpen U ∧ 0 ∈ U ∧ ContDiffOn ℝ ∞ f U ∧ Topology.IsEmbedding (U.domRestrict f) ∧
    f '' U ⊆ M ∧
    f '' U ∈ 𝓝[M] x ∧ (∀ w, ‖fderiv ℝ f 0 w‖ = ‖w‖) ∧ ‖N‖ = 1 ∧ (∀ w, ⟪N, fderiv ℝ f 0 w⟫_ℝ = 0) ∧
    (∀ w, P (fderiv ℝ f 0 w) = w) ∧ (∀ y, fderiv ℝ f 0 (P y) + ⟪N, y⟫_ℝ • N = y) ∧
    ∑ i : Fin n, ⟪N, fderiv ℝ (fderiv ℝ f) 0
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)⟫_ℝ = 0

theorem taylor2' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : E → ℝ) (u : E)
    (hh : ContDiffAt ℝ 2 h u) :
    (fun z => h (u + z) - h u - fderiv ℝ h u z - (1/2) * fderiv ℝ (fderiv ℝ h) u z z)
      =o[𝓝 0] fun z => ‖z‖ ^ 2 := by
  have hu0 : u + 0 = u := add_zero u
  have hc : ContDiffAt ℝ 2 (fun z => h (u + z)) 0 :=
    ContDiffAt.comp 0 (by rw [hu0]; exact hh) (contDiffAt_const.add contDiffAt_id)
  set g : E → ℝ := fun z => h (u + z) - h u - fderiv ℝ h u z with hg
  have hgc : ContDiffAt ℝ 2 g 0 :=
    (hc.sub contDiffAt_const).sub (fderiv ℝ h u).contDiff.contDiffAt
  have ht : Tendsto (fun z : E => u + z) (𝓝 0) (𝓝 u) := by
    have : Continuous fun z : E => u + z := by fun_prop
    simpa using this.tendsto 0
  have hev : fderiv ℝ g =ᶠ[𝓝 0] fun z => fderiv ℝ h (u + z) - fderiv ℝ h u := by
    filter_upwards [ht.eventually (hh.eventually (by simp))] with z hz
    have a : HasFDerivAt (fun z => h (u + z)) (fderiv ℝ h (u + z)) z :=
      ((hz.differentiableAt (by norm_num)).hasFDerivAt.comp z ((hasFDerivAt_id z).const_add u)).congr_fderiv
        (ContinuousLinearMap.ext fun w => rfl)
    exact ((a.sub_const (h u)).sub (fderiv ℝ h u).hasFDerivAt).fderiv
  have h1 : fderiv ℝ g 0 = 0 := by
    rw [hev.self_of_nhds]
    change fderiv ℝ h (u + 0) - fderiv ℝ h u = 0
    rw [hu0, sub_self]
  have h2 : fderiv ℝ (fderiv ℝ g) 0 = fderiv ℝ (fderiv ℝ h) u := by
    rw [hev.fderiv_eq]
    have hd : HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) u) (u + 0) := by
      rw [hu0]
      exact ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
    exact (((hd.comp (0:E) ((hasFDerivAt_id (0:E)).const_add u)).congr_fderiv
        (ContinuousLinearMap.ext fun w => rfl)).sub_const (fderiv ℝ h u)).fderiv
  have := taylor2 g hgc (by simp [hg]) h1
  rw [h2] at this
  exact this

theorem graph_good {n : ℕ} {M : Set (EuclideanSpace ℝ (Fin (n+1)))}
    {x0 ν N : EuclideanSpace ℝ (Fin (n+1))}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n+1))}
    {P : EuclideanSpace ℝ (Fin (n+1)) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {V : Set (EuclideanSpace ℝ (Fin n))}
    (hL : ∀ w, ‖L w‖ = ‖w‖) (hν : ‖ν‖ = 1) (hνL : ∀ w, ⟪ν, L w⟫_ℝ = 0)
    (hP : ∀ x w, ⟪P x, w⟫_ℝ = ⟪x, L w⟫_ℝ) (hdec : ∀ x, L (P x) + ⟪ν, x⟫_ℝ • ν = x)
    (hV : IsOpen V) (hh : ContDiffOn ℝ 2 h V) (hFM : ∀ u ∈ V, x0 + L u + h u • ν ∈ M)
    (u : EuclideanSpace ℝ (Fin n)) (hu : u ∈ V) (q : EuclideanSpace ℝ (Fin n))
    (hq : ∀ w, fderiv ℝ h u w = ⟪q, w⟫_ℝ) (hG : Good M (x0 + L u + h u • ν) N) :
    (∃ β : ℝ, N = β • (ν - L q) ∧ β ^ 2 * (1 + ‖q‖ ^ 2) = 1) ∧
    (1 + ‖q‖ ^ 2) * ∑ i, fderiv ℝ (fderiv ℝ h) u (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) =
      fderiv ℝ (fderiv ℝ h) u q q := by
  obtain ⟨f, U, Px, hf0, hU, h0, hf, he, -, hn, hfL, hN1, hN, hPx, hdx, htr⟩ := hG
  have hha : ContDiffAt ℝ 2 h u := hh.contDiffAt (hV.mem_nhds hu)
  have hhd : HasFDerivAt h (fderiv ℝ h u) u := (hha.differentiableAt (by norm_num)).hasFDerivAt
  have hline : ∀ w : EuclideanSpace ℝ (Fin n), HasDerivAt (fun t : ℝ => u + t • w) w 0 := by
    intro w
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add u
  have hlt : ∀ w : EuclideanSpace ℝ (Fin n), Tendsto (fun t : ℝ => u + t • w) (𝓝 0) (𝓝 u) := by
    intro w
    have := (hline w).continuousAt.tendsto
    simpa using this
  have key : ∀ w, ⟪N, L w + ⟪q, w⟫_ℝ • ν⟫_ℝ = 0 ∧ ∀ κ : ℝ,
      Tendsto (fun t : ℝ => (t⁻¹) ^ 2 * ⟪N, (x0 + L (u + t • w) + h (u + t • w) • ν) -
        (x0 + L u + h u • ν)⟫_ℝ) (𝓝[≠] 0) (𝓝 κ) →
      κ = (1/2) * ⟪N, fderiv ℝ (fderiv ℝ f) 0 (Px (L w + ⟪q, w⟫_ℝ • ν)) (Px (L w + ⟪q, w⟫_ℝ • ν))⟫_ℝ := by
    intro w
    refine curve_lemma hf0 hU h0 hf he hn N Px hN hPx
      (fun t : ℝ => x0 + L (u + t • w) + h (u + t • w) • ν) _ (by simp) ?_ ?_
    · filter_upwards [(hlt w).eventually (hV.mem_nhds hu)] with t ht
      exact hFM _ ht
    · have a : HasDerivAt (fun t : ℝ => L (u + t • w)) (L w) 0 :=
        L.hasFDerivAt.comp_hasDerivAt (0:ℝ) (hline w)
      have b : HasDerivAt (fun t : ℝ => h (u + t • w)) (⟪q, w⟫_ℝ) 0 := by
        rw [← hq]
        exact HasFDerivAt.comp_hasDerivAt (0:ℝ) (by simpa using hhd) (hline w)
      exact (a.const_add x0).add (b.smul_const ν)
  set β := ⟪ν, N⟫_ℝ with hβ
  have hPN : P N = -(β • q) := by
    refine ext_inner_right ℝ fun w => ?_
    have := (key w).1
    rw [inner_add_right, real_inner_smul_right, ← hP, real_inner_comm ν N, ← hβ] at this
    rw [inner_neg_left, real_inner_smul_left]; linarith
  have hNe : N = β • (ν - L q) := by
    have := hdec N
    rw [hPN, map_neg, map_smul, ← hβ] at this
    rw [smul_sub]
    exact this.symm.trans (by abel)
  have hsq : ‖ν - L q‖ ^ 2 = 1 + ‖q‖ ^ 2 := by
    rw [norm_sub_sq_real, hνL, hL, hν]; ring
  have hβW : β ^ 2 * (1 + ‖q‖ ^ 2) = 1 := by
    have : ‖β • (ν - L q)‖ ^ 2 = 1 := by rw [← hNe, hN1, one_pow]
    rwa [norm_smul, mul_pow, hsq, Real.norm_eq_abs, sq_abs] at this
  have hβ0 : β ≠ 0 := by intro h; rw [h] at hβW; norm_num at hβW
  refine ⟨⟨β, hNe, hβW⟩, ?_⟩
  set R : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Px.comp (L + (innerSL ℝ q).smulRight ν) with hR
  have hRa : ∀ w, R w = Px (L w + ⟪q, w⟫_ℝ • ν) := fun w => by simp [hR]
  set B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin (n+1))) ℝ
        (innerSL ℝ N)).comp (fderiv ℝ (fderiv ℝ f) 0) with hB
  have hBa : ∀ v w, B v w = ⟪N, fderiv ℝ (fderiv ℝ f) 0 v w⟫_ℝ := fun v w => rfl
  refine trace_alg _ B (fun v w => (hha.isSymmSndFDerivAt (by simp)) v w) R q β hβ0 ?_ ?_ ?_
  · intro w
    have e := hdx (L w + ⟪q, w⟫_ℝ • ν)
    rw [(key w).1, zero_smul, add_zero] at e
    rw [hRa, ← hfL, e, norm_add_sq_real, real_inner_smul_right, real_inner_comm ν (L w), hνL, hL, norm_smul, hν,
      mul_one, Real.norm_eq_abs, sq_abs]
    ring
  · simpa only [hBa] using htr
  · intro w
    have hz : Tendsto (fun t : ℝ => t • w) (𝓝 0) (𝓝 0) := by
      have : Continuous fun t : ℝ => t • w := by fun_prop
      simpa using this.tendsto 0
    have t1 := (taylor2' h u hha).comp_tendsto hz
    have t2 : (fun t : ℝ => h (u + t • w) - h u - fderiv ℝ h u (t • w) -
        (1/2) * fderiv ℝ (fderiv ℝ h) u (t • w) (t • w)) =o[𝓝 0] fun t : ℝ => t ^ 2 := by
      refine t1.trans_isBigO (Asymptotics.IsBigO.of_bound (‖w‖ ^ 2) (Eventually.of_forall fun t => ?_))
      simp only [Function.comp, norm_smul, norm_pow, norm_mul, norm_norm]
      rw [mul_pow, mul_comm]
    have t3 := (t2.mono (nhdsWithin_le_nhds (s := {0}ᶜ))).tendsto_inv_smul_nhds_zero
    have t4 := (t3.add_const ((1/2) * fderiv ℝ (fderiv ℝ h) u w w)).const_mul β
    rw [zero_add] at t4
    have := (key w).2 _ (t4.congr' ?_)
    · rw [hRa, hBa]; linarith
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : t ≠ 0 := ht
      have e1 : (x0 + L (u + t • w) + h (u + t • w) • ν) - (x0 + L u + h u • ν) =
          t • L w + (h (u + t • w) - h u) • ν := by
        rw [map_add, map_smul, sub_smul]; abel
      have e2 : ⟪N, L w⟫_ℝ = - (β * ⟪q, w⟫_ℝ) := by
        rw [← hP, hPN, inner_neg_left, real_inner_smul_left]
      rw [e1, inner_add_right, real_inner_smul_right, real_inner_smul_right, e2,
        real_inner_comm ν N, ← hβ]
      simp only [map_smul, smul_apply, smul_eq_mul, hq, real_inner_smul_right]
      field_simp
      ring

theorem div_int_zero {n : ℕ} (Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hY : ContDiff ℝ 1 Y) (hc : HasCompactSupport Y) :
    ∫ u, ∑ i, ⟪fderiv ℝ Y u (EuclideanSpace.single i 1), EuclideanSpace.single i (1:ℝ)⟫_ℝ
      ∂(Measure.hausdorffMeasure (n:ℝ)) = 0 := by
  haveI := haarH n
  have key : ∀ i : Fin n, Integrable (fun u => ⟪fderiv ℝ Y u (EuclideanSpace.single i 1),
      EuclideanSpace.single i (1:ℝ)⟫_ℝ) (Measure.hausdorffMeasure (n:ℝ)) ∧
      ∫ u, ⟪fderiv ℝ Y u (EuclideanSpace.single i 1), EuclideanSpace.single i (1:ℝ)⟫_ℝ
      ∂(Measure.hausdorffMeasure (n:ℝ)) = 0 := by
    intro i
    set g : EuclideanSpace ℝ (Fin n) → ℝ := fun u => innerSL ℝ (EuclideanSpace.single i (1:ℝ)) (Y u) with hg
    have hgC : ContDiff ℝ 1 g := (innerSL ℝ (EuclideanSpace.single i (1:ℝ))).contDiff.comp hY
    have hgc : HasCompactSupport g := hc.comp_left (map_zero _)
    have hgd : ∀ u, fderiv ℝ g u (EuclideanSpace.single i 1) =
        ⟪fderiv ℝ Y u (EuclideanSpace.single i 1), EuclideanSpace.single i (1:ℝ)⟫_ℝ := by
      intro u
      have := ((innerSL ℝ (EuclideanSpace.single i (1:ℝ))).hasFDerivAt.comp u
        ((hY.differentiable (by norm_num)) u).hasFDerivAt).fderiv
      rw [real_inner_comm]
      exact congrArg (fun T => T (EuclideanSpace.single i 1)) this
    have hi : Integrable (fun u => fderiv ℝ g u (EuclideanSpace.single i 1))
        (Measure.hausdorffMeasure (n:ℝ)) :=
      ((hgC.continuous_fderiv (by norm_num)).clm_apply continuous_const).integrable_of_hasCompactSupport
        (hgc.fderiv_apply ℝ _)
    have hz := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := (Measure.hausdorffMeasure (n:ℝ) : Measure (EuclideanSpace ℝ (Fin n))))
      (f := fun _ => (1:ℝ)) (g := g) (v := EuclideanSpace.single i 1) (by simp) (by simpa using hi)
      (by simpa using hgC.continuous.integrable_of_hasCompactSupport hgc)
      (fun x _ => differentiableAt_const _) (fun x _ => (hgC.differentiable (by norm_num)) x)
    simp only [one_mul] at hz
    simp only [← hgd]
    exact ⟨hi, by rw [hz]; simp⟩
  rw [integral_finset_sum _ fun i _ => (key i).1]
  exact Finset.sum_eq_zero fun i _ => (key i).2

theorem divfree {n : ℕ} (q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n)) (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hq : HasFDerivAt q H u) (hH : ∀ v w, ⟪H v, w⟫_ℝ = ⟪v, H w⟫_ℝ)
    (hm : (1 + ‖q u‖ ^ 2) * ∑ i, ⟪H (EuclideanSpace.single i 1), EuclideanSpace.single i (1:ℝ)⟫_ℝ =
      ⟪H (q u), q u⟫_ℝ) (a : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    ∃ D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n), HasFDerivAt (fun u => √(1 + ‖q u‖ ^ 2) • a +
      ((α - ⟪a, q u⟫_ℝ) * (√(1 + ‖q u‖ ^ 2))⁻¹) • q u) D u ∧
      ∑ i, ⟪D (EuclideanSpace.single i 1), EuclideanSpace.single i (1:ℝ)⟫_ℝ = 0 := by
  have h0 : (0:ℝ) < 1 + ‖q u‖ ^ 2 := by positivity
  have hW := Real.sq_sqrt h0.le
  have hp : 0 < √(1 + ‖q u‖ ^ 2) := Real.sqrt_pos.2 h0
  obtain ⟨DW, hDW, hDWv⟩ : ∃ DW : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
      HasFDerivAt (fun u => √(1 + ‖q u‖ ^ 2)) DW u ∧
      ∀ w, DW w = ⟪q u, H w⟫_ℝ / √(1 + ‖q u‖ ^ 2) := by
    refine ⟨_, (hq.norm_sq.const_add 1).sqrt h0.ne', fun w => ?_⟩
    simp
    field_simp
  set r : EuclideanSpace ℝ (Fin n) → ℝ := fun u => (α - ⟪a, q u⟫_ℝ) * (√(1 + ‖q u‖ ^ 2))⁻¹ with hr
  obtain ⟨Dr, hDr, hDrv⟩ : ∃ Dr : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ, HasFDerivAt r Dr u ∧
      ∀ w, Dr w = (α - ⟪a, q u⟫_ℝ) * (-((√(1 + ‖q u‖ ^ 2)) ^ 2)⁻¹ * DW w) +
        (√(1 + ‖q u‖ ^ 2))⁻¹ * (-⟪a, H w⟫_ℝ) := by
    have h1 : HasFDerivAt (fun u => α - ⟪a, q u⟫_ℝ) (-((innerSL ℝ a).comp H)) u :=
      ((innerSL ℝ a).hasFDerivAt.comp u hq).const_sub α
    have h2 := (hasDerivAt_inv hp.ne').comp_hasFDerivAt u hDW
    exact ⟨_, h1.mul h2, fun w => by simp⟩
  refine ⟨_, (hDW.smul_const a).add (hDr.smul hq), ?_⟩
  have e : ∀ i : Fin n, ⟪(DW.smulRight a + (r u • H + Dr.smulRight (q u))) (EuclideanSpace.single i 1),
      EuclideanSpace.single i (1:ℝ)⟫_ℝ =
      DW (EuclideanSpace.single i 1) * ⟪a, EuclideanSpace.single i (1:ℝ)⟫_ℝ +
      (r u * ⟪H (EuclideanSpace.single i 1), EuclideanSpace.single i (1:ℝ)⟫_ℝ +
       Dr (EuclideanSpace.single i 1) * ⟪q u, EuclideanSpace.single i (1:ℝ)⟫_ℝ) := by
    intro i
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, inner_add_left,
      real_inner_smul_left]
  refine (Finset.sum_congr rfl fun i _ => e i).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_coord, sum_coord, ← Finset.mul_sum,
    hDrv, hDWv, hDWv]
  have s1 : ⟪q u, H a⟫_ℝ = ⟪a, H (q u)⟫_ℝ := by rw [← hH, real_inner_comm]
  have s2 : ⟪H (q u), q u⟫_ℝ = ⟪q u, H (q u)⟫_ℝ := real_inner_comm _ _
  rw [s2, ← hW] at hm
  have hr' : r u = (α - ⟪a, q u⟫_ℝ) * (√(1 + ‖q u‖ ^ 2))⁻¹ := rfl
  rw [s1, hr', ← hm]
  field_simp
  ring

theorem local_fv {n : ℕ} {M : Set (EuclideanSpace ℝ (Fin (n+1)))} (hM : IsClosed M)
    (N : EuclideanSpace ℝ (Fin (n+1)) → EuclideanSpace ℝ (Fin (n+1)))
    (hN : ∀ x ∈ M, Good M x (N x)) (x0 : EuclideanSpace ℝ (Fin (n+1))) (hx0 : x0 ∈ M)
    (a : EuclideanSpace ℝ (Fin (n+1))) :
    ∃ O : Set (EuclideanSpace ℝ (Fin (n+1))), IsOpen O ∧ x0 ∈ O ∧
      ContinuousOn (fun x => ⟪a, N x⟫_ℝ • N x) (M ∩ O) ∧
      ∀ φ : EuclideanSpace ℝ (Fin (n+1)) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ O →
        ∫ x in M, fderiv ℝ φ x (a - ⟪a, N x⟫_ℝ • N x) ∂(Measure.hausdorffMeasure (n:ℝ)) = 0 := by
  classical
  obtain ⟨f, U, -, hf0, hU, h0, hf, he, hfM, hn, hfL, -⟩ := hN x0 hx0
  obtain ⟨L, ν, P, h, V, O, hL, hν, hνL, hPL, hP, hdec, hV, hO, hxO, hh, hFV, hFi⟩ :=
    graph_exists hf0 hfL hU h0 hf he hfM hn
  have hPν : P ν = 0 := ext_inner_right ℝ fun w => by rw [hP, hνL, inner_zero_left]
  set Gq : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ∑ i, (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1:ℝ))).smulRight
      (EuclideanSpace.single i (1:ℝ)) with hGq
  have hGi : ∀ T w, ⟪Gq T, w⟫_ℝ = T w := by
    intro T w
    have : Gq T = ∑ i, T (EuclideanSpace.single i 1) • EuclideanSpace.single i (1:ℝ) := by
      simp [hGq, sum_apply]
    rw [this, sum_inner, ← sum_coord T w]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left, real_inner_comm]
  set q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun u => Gq (fderiv ℝ h u) with hqd
  have hqv : ∀ u w, fderiv ℝ h u w = ⟪q u, w⟫_ℝ := fun u w => (hGi _ _).symm
  set F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n+1)) := fun u => x0 + L u + h u • ν with hF
  have hPF : ∀ u, P (F u - x0) = u := by
    intro u
    have : F u - x0 = L u + h u • ν := by simp only [hF]; abel
    rw [this, map_add, map_smul, hPν, smul_zero, add_zero, hPL]
  have hFU : F '' V = M ∩ O := by
    ext y; constructor
    · rintro ⟨u, hu, rfl⟩; exact hFV u hu
    · intro hy; exact ⟨_, (hFi y hy).1, (hFi y hy).2⟩
  have hgood := fun u (hu : u ∈ V) => graph_good hL hν hνL hP hdec hV hh (fun u hu => (hFV u hu).1)
    u hu (q u) (hqv u) (hN _ (hFV u hu).1)
  have hTf : ∀ u ∈ V, ⟪a, N (F u)⟫_ℝ • N (F u) =
      ((1 + ‖q u‖ ^ 2)⁻¹ * ⟪a, ν - L (q u)⟫_ℝ) • (ν - L (q u)) := by
    intro u hu
    obtain ⟨⟨β, hβ, hβ2⟩, -⟩ := hgood u hu
    have h1 : (1 + ‖q u‖ ^ 2)⁻¹ = β ^ 2 := by
      have : (0:ℝ) < 1 + ‖q u‖ ^ 2 := by positivity
      field_simp; linarith
    have hβ' : N (F u) = β • (ν - L (q u)) := hβ
    rw [hβ', h1, real_inner_smul_right, smul_smul]
    congr 1; ring
  have hqC : ∀ u ∈ V, ContDiffAt ℝ 1 q u := fun u hu =>
    Gq.contDiff.contDiffAt.comp u ((hh.contDiffAt (hV.mem_nhds hu)).fderiv_right (by norm_num))
  have hqc : ContinuousOn q V := fun u hu => (hqC u hu).continuousAt.continuousWithinAt
  have hTc : ContinuousOn (fun x => ⟪a, N x⟫_ℝ • N x) (M ∩ O) := by
    have h1 : ContinuousOn (fun u => ((1 + ‖q u‖ ^ 2)⁻¹ * ⟪a, ν - L (q u)⟫_ℝ) • (ν - L (q u))) V := by
      have h2 : ContinuousOn (fun u => ν - L (q u)) V :=
        continuousOn_const.sub (L.continuous.comp_continuousOn hqc)
      refine ContinuousOn.smul (ContinuousOn.mul (ContinuousOn.inv₀
        (continuousOn_const.add (hqc.norm.pow 2)) fun u _ => by
          have : (0:ℝ) < 1 + ‖q u‖ ^ 2 := by positivity
          exact this.ne')
        (continuousOn_const.inner h2)) h2
    have h3 : ContinuousOn (fun x => P (x - x0)) (M ∩ O) := by fun_prop
    refine (h1.comp h3 fun y hy => (hFi y hy).1).congr fun y hy => ?_
    have := hTf _ (hFi y hy).1
    rw [show F (P (y - x0)) = y from (hFi y hy).2] at this
    exact this
  refine ⟨O, hO, hxO, hTc, fun φ hφ hφc hφO => ?_⟩
  have hφd := hφ.continuous_fderiv (by norm_num)
  have hMO : MeasurableSet (M ∩ O) := hM.measurableSet.inter hO.measurableSet
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hM.measurableSet
    (Set.inter_subset_left : M ∩ O ⊆ M) (fun x hx => by
      have : x ∉ tsupport φ := fun hxs => hx.2 ⟨hx.1, hφO hxs⟩
      rw [fderiv_of_notMem_tsupport ℝ this]; rfl), ← hFU]
  have hJ0 : ∀ u, (0:ℝ) < 1 + ‖q u‖ ^ 2 := fun u => by positivity
  have hFs : ∀ u ∈ V, HasStrictFDerivAt F (L + (fderiv ℝ h u).smulRight ν) u := by
    intro u hu
    exact (L.hasStrictFDerivAt.const_add x0).add
      (((hh.contDiffAt (hV.mem_nhds hu)).hasStrictFDerivAt (by norm_num)).smul_const ν)
  have hFc : ContinuousOn F V := fun u hu => (hFs u hu).hasFDerivAt.continuousAt.continuousWithinAt
  rw [area_int V hV F hFc (fun x => P (x - x0)) (by fun_prop) (fun u _ => hPF u)
    (fun u => √(1 + ‖q u‖ ^ 2)) (continuousOn_const.add (hqc.norm.pow 2)).sqrt
    (fun u => Real.sqrt_pos.2 (hJ0 u)) (by rw [hFU]; exact hMO) (by
      intro u hu
      obtain ⟨S, hS1, hS2⟩ := stretch (q u)
      refine ⟨S, _, hS1, hFs u hu, fun w => ?_, fun w => ?_⟩
      · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        rw [hS2]; nlinarith [sq_nonneg (⟪q u, w⟫_ℝ)]
      · refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        rw [hS2]
        change ‖L w + fderiv ℝ h u w • ν‖ ^ 2 = _
        rw [hqv, norm_add_sq_real, real_inner_smul_right, real_inner_comm ν (L w), hνL, hL, norm_smul, hν,
          mul_one, Real.norm_eq_abs, sq_abs]
        ring)
    _ (by
      rw [hFU]
      exact hφd.continuousOn.clm_apply (continuousOn_const.sub hTc))]
  set Va : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun u => √(1 + ‖q u‖ ^ 2) • P a +
      ((⟪ν, a⟫_ℝ - ⟪P a, q u⟫_ℝ) * (√(1 + ‖q u‖ ^ 2))⁻¹) • q u with hVa
  set Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun u =>
    if u ∈ V then φ (F u) • Va u else 0 with hYd
  set K : Set (EuclideanSpace ℝ (Fin n)) := (fun x => P (x - x0)) '' (M ∩ tsupport φ) with hK
  have hKc : IsCompact K := (hφc.isCompact.inter_left hM).image (by fun_prop)
  have hKV : K ⊆ V := by
    rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩; exact (hFi x ⟨hx1, hφO hx2⟩).1
  have hY0 : ∀ u, u ∉ K → Y u = 0 := by
    intro u hu
    simp only [hYd]
    split_ifs with huV
    · have : φ (F u) = 0 := by
        by_contra hne
        exact hu ⟨F u, ⟨(hFV u huV).1, subset_tsupport _ hne⟩, hPF u⟩
      rw [this, zero_smul]
    · rfl
  have hYV : ∀ u ∈ V, Y =ᶠ[𝓝 u] fun u => φ (F u) • Va u := by
    intro u hu
    filter_upwards [hV.mem_nhds hu] with v hv
    simp only [hYd, if_pos hv]
  have hYK : ∀ u, u ∉ K → Y =ᶠ[𝓝 u] fun _ => 0 := by
    intro u hu
    filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hu] with v hv
    exact hY0 v hv
  have hYC : ContDiff ℝ 1 Y := by
    rw [contDiff_iff_contDiffAt]
    intro u
    by_cases hu : u ∈ V
    · refine ContDiffAt.congr_of_eventuallyEq ?_ (hYV u hu)
      have h1 : ContDiffAt ℝ 1 F u := (contDiffAt_const.add L.contDiff.contDiffAt).add
        (((hh.contDiffAt (hV.mem_nhds hu)).of_le (by norm_num)).smul contDiffAt_const)
      have h2 := hqC u hu
      have h3 : ContDiffAt ℝ 1 (fun u => √(1 + ‖q u‖ ^ 2)) u :=
        (contDiffAt_const.add (h2.norm_sq ℝ)).sqrt (hJ0 u).ne'
      exact (hφ.contDiffAt.comp u h1).smul ((h3.smul contDiffAt_const).add
        (((contDiffAt_const.sub (contDiffAt_const.inner ℝ h2)).mul
          (h3.inv (Real.sqrt_pos.2 (hJ0 u)).ne')).smul h2))
    · exact contDiffAt_const.congr_of_eventuallyEq (hYK u fun h => hu (hKV h))
  have hYc : HasCompactSupport Y := HasCompactSupport.intro hKc hY0
  refine Eq.trans ?_ ((setIntegral_eq_integral_of_forall_compl_eq_zero (s := V) (fun u hu => by
    rw [(hYK u fun h => hu (hKV h)).fderiv_eq]; simp)).trans (div_int_zero Y hYC hYc))
  refine setIntegral_congr_fun hV.measurableSet fun u hu => ?_
  have hha := hh.contDiffAt (hV.mem_nhds hu)
  have hqD : HasFDerivAt q (Gq.comp (fderiv ℝ (fderiv ℝ h) u)) u :=
    Gq.hasFDerivAt.comp u
      ((hha.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hHv : ∀ v w, ⟪(Gq.comp (fderiv ℝ (fderiv ℝ h) u)) v, w⟫_ℝ = fderiv ℝ (fderiv ℝ h) u v w :=
    fun v w => hGi _ _
  have hsym : ∀ v w, fderiv ℝ (fderiv ℝ h) u v w = fderiv ℝ (fderiv ℝ h) u w v :=
    fun v w => (hha.isSymmSndFDerivAt (by simp)) v w
  obtain ⟨D, hD, hD0⟩ := divfree q u _ hqD
    (fun v w => by rw [hHv, real_inner_comm, hHv, hsym])
    (by simp only [hHv]; exact (hgood u hu).2) (P a) ⟪ν, a⟫_ℝ
  have hφF : HasFDerivAt (fun u => φ (F u)) ((fderiv ℝ φ (F u)).comp (L + (fderiv ℝ h u).smulRight ν)) u :=
    ((hφ.differentiable (by norm_num)) (F u)).hasFDerivAt.comp u (hFs u hu).hasFDerivAt
  have hYD := (hφF.smul hD).congr_of_eventuallyEq (hYV u hu)
  have hval : L (Va u) + ⟪q u, Va u⟫_ℝ • ν = √(1 + ‖q u‖ ^ 2) • (a - ⟪a, N (F u)⟫_ℝ • N (F u)) := by
    rw [hTf u hu]
    have hW := Real.sq_sqrt (hJ0 u).le
    have hp := Real.sqrt_pos.2 (hJ0 u)
    set W := √(1 + ‖q u‖ ^ 2) with hWd
    rw [← hW]
    have hq2 : ‖q u‖ ^ 2 = W ^ 2 - 1 := by linarith
    have hs : ⟪a, ν - L (q u)⟫_ℝ = ⟪ν, a⟫_ℝ - ⟪P a, q u⟫_ℝ := by
      rw [inner_sub_right, ← hP, real_inner_comm]
    have hv : Va u = W • P a + ((⟪ν, a⟫_ℝ - ⟪P a, q u⟫_ℝ) * W⁻¹) • q u := rfl
    have ha : a = L (P a) + ⟪ν, a⟫_ℝ • ν := (hdec a).symm
    rw [hs, hv, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hq2, map_add, map_smul, map_smul, real_inner_comm (P a) (q u)]
    set s := ⟪P a, q u⟫_ℝ
    set α := ⟪ν, a⟫_ℝ with hα
    conv_rhs => rw [ha]
    have c1 : (α - s) * W⁻¹ = W * ((W ^ 2)⁻¹ * (α - s)) := by field_simp
    have c2 : W * s + (α - s) * W⁻¹ * (W ^ 2 - 1) = W * α - W * ((W ^ 2)⁻¹ * (α - s)) := by
      field_simp; ring
    rw [c2, c1]
    module
  have hfin : ∑ i, ⟪fderiv ℝ Y u (EuclideanSpace.single i 1), EuclideanSpace.single i (1:ℝ)⟫_ℝ =
      fderiv ℝ φ (F u) (L (Va u) + ⟪q u, Va u⟫_ℝ • ν) := by
    rw [hYD.fderiv]
    have e : ∀ i : Fin n, ⟪(φ (F u) • D + ((fderiv ℝ φ (F u)).comp
        (L + (fderiv ℝ h u).smulRight ν)).smulRight (Va u)) (EuclideanSpace.single i 1),
        EuclideanSpace.single i (1:ℝ)⟫_ℝ =
        φ (F u) * ⟪D (EuclideanSpace.single i 1), EuclideanSpace.single i (1:ℝ)⟫_ℝ +
        ((fderiv ℝ φ (F u)).comp (L + (fderiv ℝ h u).smulRight ν)) (EuclideanSpace.single i 1) *
          ⟪Va u, EuclideanSpace.single i (1:ℝ)⟫_ℝ := by
      intro i
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, inner_add_left,
        real_inner_smul_left]
    refine (Finset.sum_congr rfl fun i _ => e i).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hD0, mul_zero, zero_add, sum_coord, ← hqv]
    rfl
  change √(1 + ‖q u‖ ^ 2) * fderiv ℝ φ (F u) (a - ⟪a, N (F u)⟫_ℝ • N (F u)) = _
  rw [hfin, hval, map_smul, smul_eq_mul]

theorem global_fv {n : ℕ} {M : Set (EuclideanSpace ℝ (Fin (n+1)))} (hM : IsClosed M)
    [IsFiniteMeasureOnCompacts ((Measure.hausdorffMeasure (n:ℝ) :
      Measure (EuclideanSpace ℝ (Fin (n+1)))).restrict M)]
    (N : EuclideanSpace ℝ (Fin (n+1)) → EuclideanSpace ℝ (Fin (n+1)))
    (hN : ∀ x ∈ M, Good M x (N x))
    (a : EuclideanSpace ℝ (Fin (n+1))) (φ : EuclideanSpace ℝ (Fin (n+1)) → ℝ)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    Integrable (fun x => fderiv ℝ φ x (a - ⟪a, N x⟫_ℝ • N x))
      ((Measure.hausdorffMeasure (n:ℝ)).restrict M) ∧
    ∫ x in M, fderiv ℝ φ x (a - ⟪a, N x⟫_ℝ • N x) ∂(Measure.hausdorffMeasure (n:ℝ)) = 0 := by
  have hloc := fun x hx => local_fv hM N hN x hx a
  have hTc : ContinuousOn (fun x => ⟪a, N x⟫_ℝ • N x) M := by
    intro x hx
    obtain ⟨O, hO, hxO, hc, -⟩ := hloc x hx
    exact (hc x ⟨hx, hxO⟩).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hxO)))
  have hint : ∀ φ : EuclideanSpace ℝ (Fin (n+1)) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      Integrable (fun x => fderiv ℝ φ x (a - ⟪a, N x⟫_ℝ • N x))
        ((Measure.hausdorffMeasure (n:ℝ)).restrict M) := by
    intro φ hφ hφc
    have h1 : IntegrableOn (fun x => fderiv ℝ φ x (a - ⟪a, N x⟫_ℝ • N x)) (M ∩ tsupport φ)
        ((Measure.hausdorffMeasure (n:ℝ)).restrict M) := by
      refine ContinuousOn.integrableOn_compact (hφc.isCompact.inter_left hM) ?_
      exact ((hφ.continuous_fderiv (by norm_num)).continuousOn.clm_apply
        (continuousOn_const.sub hTc)).mono Set.inter_subset_left
    refine h1.integrable_of_ae_notMem_eq_zero ?_
    rw [ae_restrict_iff' hM.measurableSet]
    refine Eventually.of_forall fun x hx hx' => ?_
    rw [fderiv_of_notMem_tsupport ℝ (fun h => hx' ⟨hx, h⟩)]; rfl
  refine ⟨hint φ hφ hφc, ?_⟩
  have key : ∃ O : Set (EuclideanSpace ℝ (Fin (n+1))), IsOpen O ∧ tsupport φ ⊆ O ∧
      ∀ φ : EuclideanSpace ℝ (Fin (n+1)) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ O →
        ∫ x in M, fderiv ℝ φ x (a - ⟪a, N x⟫_ℝ • N x) ∂(Measure.hausdorffMeasure (n:ℝ)) = 0 := by
    refine hφc.isCompact.induction_on (p := fun S => ∃ O : Set (EuclideanSpace ℝ (Fin (n+1))),
      IsOpen O ∧ S ⊆ O ∧
      ∀ φ : EuclideanSpace ℝ (Fin (n+1)) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ O →
        ∫ x in M, fderiv ℝ φ x (a - ⟪a, N x⟫_ℝ • N x) ∂(Measure.hausdorffMeasure (n:ℝ)) = 0) ?_ ?_ ?_ ?_
    · refine ⟨∅, isOpen_empty, subset_rfl, fun φ _ _ hs => ?_⟩
      refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
      change fderiv ℝ φ x _ = 0
      rw [fderiv_of_notMem_tsupport ℝ (fun h => hs h)]; rfl
    · rintro s t hst ⟨O, h1, h2, h3⟩
      exact ⟨O, h1, hst.trans h2, h3⟩
    · rintro s t ⟨O1, a1, a2, a3⟩ ⟨O2, b1, b2, b3⟩
      refine ⟨O1 ∪ O2, a1.union b1, Set.union_subset_union a2 b2, fun φ hφ hφc hs => ?_⟩
      obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
        (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin (n+1)))) (n := 1)
        (s := O1ᶜ) (t := tsupport φ \ O2) a1.isClosed_compl
        ((isClosed_tsupport φ).sdiff b1) (by
          rw [Set.disjoint_left]
          rintro x hx ⟨hx1, hx2⟩
          exact (hs hx1).elim hx hx2)
      have hχC : ContDiff ℝ 1 (χ : EuclideanSpace ℝ (Fin (n+1)) → ℝ) := χ.contMDiff.contDiff
      have c1 : ContDiff ℝ 1 (fun x => χ x * φ x) := hχC.mul hφ
      have c2 : ContDiff ℝ 1 (fun x => (1 - χ x) * φ x) := (contDiff_const.sub hχC).mul hφ
      have k1 : HasCompactSupport (fun x => χ x * φ x) := hφc.mul_left
      have k2 : HasCompactSupport (fun x => (1 - χ x) * φ x) := hφc.mul_left
      have s1 : tsupport (fun x => χ x * φ x) ⊆ O1 := by
        intro x hx
        by_contra hxO
        have := hχ0.filter_mono (nhds_le_nhdsSet (show x ∈ O1ᶜ from hxO))
        refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hx
        filter_upwards [this] with y hy
        simp [hy]
      have s2 : tsupport (fun x => (1 - χ x) * φ x) ⊆ O2 := by
        intro x hx
        by_contra hxO
        refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hx
        by_cases hxs : x ∈ tsupport φ
        · have := hχ1.filter_mono (nhds_le_nhdsSet (show x ∈ tsupport φ \ O2 from ⟨hxs, hxO⟩))
          filter_upwards [this] with y hy
          simp [hy]
        · filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hxs] with y hy
          simp [hy]
      have e : ∀ x, fderiv ℝ φ x (a - ⟪a, N x⟫_ℝ • N x) =
          fderiv ℝ (fun x => χ x * φ x) x (a - ⟪a, N x⟫_ℝ • N x) +
          fderiv ℝ (fun x => (1 - χ x) * φ x) x (a - ⟪a, N x⟫_ℝ • N x) := by
        intro x
        have h1 := ((c1.differentiable (by norm_num)) x).hasFDerivAt.add
          ((c2.differentiable (by norm_num)) x).hasFDerivAt
        have h2 : ((fun x => χ x * φ x) + fun x => (1 - χ x) * φ x) = φ := by
          funext y; simp only [Pi.add_apply]; ring
        have h3 := h1.fderiv
        rw [h2] at h3
        rw [h3]; rfl
      simp only [e]
      rw [integral_add (hint _ c1 k1) (hint _ c2 k2), a3 _ c1 k1 s1, b3 _ c2 k2 s2, add_zero]
    · intro x _
      by_cases hx : x ∈ M
      · obtain ⟨O, hO, hxO, -, h3⟩ := hloc x hx
        exact ⟨O, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hxO), O, hO, subset_rfl, h3⟩
      · refine ⟨Mᶜ, mem_nhdsWithin_of_mem_nhds (hM.isOpen_compl.mem_nhds hx), Mᶜ, hM.isOpen_compl,
          subset_rfl, fun φ _ _ hs => ?_⟩
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
        rw [fderiv_of_notMem_tsupport ℝ (fun h => hs h hx)]; rfl
  obtain ⟨O, -, h2, h3⟩ := key
  exact h3 φ hφ hφc h2

theorem radial_ineq {n : ℕ} {M : Set (EuclideanSpace ℝ (Fin (n+1)))} (hM : IsClosed M)
    [IsFiniteMeasureOnCompacts ((Measure.hausdorffMeasure (n:ℝ) :
      Measure (EuclideanSpace ℝ (Fin (n+1)))).restrict M)]
    (N : EuclideanSpace ℝ (Fin (n+1)) → EuclideanSpace ℝ (Fin (n+1)))
    (hN : ∀ x ∈ M, Good M x (N x)) (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 1 ψ) (hψd : ∀ s, deriv ψ s ≤ 0)
    (R : ℝ) (hR : 0 ≤ R) (hψ0 : ∀ s, R ^ 2 ≤ s → ψ s = 0) :
    ∫ x in M, (n * ψ (‖x‖ ^ 2) + 2 * (deriv ψ (‖x‖ ^ 2) * ‖x‖ ^ 2))
      ∂(Measure.hausdorffMeasure (n:ℝ)) ≤ 0 := by
  have hψ0' : ∀ s, R ^ 2 < s → deriv ψ s = 0 := by
    intro s hs
    have : ψ =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [lt_mem_nhds hs] with t ht using hψ0 t ht.le
    rw [this.deriv_eq]; simp
  have hout : ∀ x : EuclideanSpace ℝ (Fin (n+1)), x ∉ Metric.closedBall 0 R → R ^ 2 < ‖x‖ ^ 2 := by
    intro x hx
    have : R < ‖x‖ := by simpa using hx
    exact pow_lt_pow_left₀ this hR (by norm_num)
  have hψc : Continuous (deriv ψ) := hψ.continuous_deriv (by norm_num)
  set φ : Fin (n+1) → EuclideanSpace ℝ (Fin (n+1)) → ℝ := fun k x =>
    innerSL ℝ (EuclideanSpace.single k (1:ℝ)) x * ψ (‖x‖ ^ 2) with hφ
  have hφC : ∀ k, ContDiff ℝ 1 (φ k) := fun k =>
    (innerSL ℝ (EuclideanSpace.single k (1:ℝ))).contDiff.mul (hψ.comp (contDiff_norm_sq ℝ))
  have hφc : ∀ k, HasCompactSupport (φ k) := fun k =>
    HasCompactSupport.intro (isCompact_closedBall 0 R) fun x hx => by
      simp only [hφ, hψ0 _ (hout x hx).le, mul_zero]
  have hφd : ∀ k x v, fderiv ℝ (φ k) x v = ⟪v, EuclideanSpace.single k (1:ℝ)⟫_ℝ * ψ (‖x‖ ^ 2) +
      ⟪x, EuclideanSpace.single k (1:ℝ)⟫_ℝ * (deriv ψ (‖x‖ ^ 2) * (2 * ⟪x, v⟫_ℝ)) := by
    intro k x v
    have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (n+1)) => ψ (‖x‖ ^ 2)) _ x :=
      ((hψ.differentiable (by norm_num)) (‖x‖ ^ 2)).hasDerivAt.comp_hasFDerivAt x
        ((hasFDerivAt_id x).norm_sq)
    have h2 := ((innerSL ℝ (EuclideanSpace.single k (1:ℝ))).hasFDerivAt (x := x)).mul h1
    have h3 := h2.fderiv
    have h4 := congrArg (fun T => T v) h3
    refine h4.trans ?_
    rw [real_inner_comm _ v, real_inner_comm _ x]
    simp
    ring
  have hg := fun k => global_fv hM N hN (EuclideanSpace.single k (1:ℝ)) (φ k) (hφC k) (hφc k)
  have hsum : ∫ x in M, ∑ k, fderiv ℝ (φ k) x (EuclideanSpace.single k (1:ℝ) -
      ⟪EuclideanSpace.single k (1:ℝ), N x⟫_ℝ • N x) ∂(Measure.hausdorffMeasure (n:ℝ)) = 0 := by
    rw [integral_finset_sum _ fun k _ => (hg k).1]
    exact Finset.sum_eq_zero fun k _ => (hg k).2
  rw [← hsum]
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin (n+1)) =>
      (n * ψ (‖x‖ ^ 2) + 2 * (deriv ψ (‖x‖ ^ 2) * ‖x‖ ^ 2)) := by
    have := hψ.continuous
    fun_prop
  refine integral_mono_ae (hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall 0 R) fun x hx => by
      simp only [hψ0 _ (hout x hx).le, hψ0' _ (hout x hx)]; ring))
    (integrable_finset_sum _ fun k _ => (hg k).1) ?_
  refine (ae_restrict_iff' hM.measurableSet).2 (Eventually.of_forall fun x hx => ?_)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hN1, -⟩ := hN x hx
  have t1 : ∀ k : Fin (n+1), ⟪EuclideanSpace.single k (1:ℝ), EuclideanSpace.single k (1:ℝ)⟫_ℝ = 1 := by
    intro k; simp
  have e : ∀ k : Fin (n+1), fderiv ℝ (φ k) x (EuclideanSpace.single k (1:ℝ) -
      ⟪EuclideanSpace.single k (1:ℝ), N x⟫_ℝ • N x) =
      ψ (‖x‖ ^ 2) - ψ (‖x‖ ^ 2) * (innerSL ℝ (N x) (EuclideanSpace.single k 1) *
        ⟪N x, EuclideanSpace.single k (1:ℝ)⟫_ℝ) +
      2 * deriv ψ (‖x‖ ^ 2) * (innerSL ℝ x (EuclideanSpace.single k 1) *
        ⟪x, EuclideanSpace.single k (1:ℝ)⟫_ℝ) -
      2 * deriv ψ (‖x‖ ^ 2) * ⟪x, N x⟫_ℝ * (innerSL ℝ x (EuclideanSpace.single k 1) *
        ⟪N x, EuclideanSpace.single k (1:ℝ)⟫_ℝ) := by
    intro k
    rw [hφd]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, t1,
      innerSL_apply_apply]
    rw [real_inner_comm (N x) (EuclideanSpace.single k (1:ℝ))]
    ring
  change _ ≤ ∑ k, fderiv ℝ (φ k) x (EuclideanSpace.single k (1:ℝ) -
      ⟪EuclideanSpace.single k (1:ℝ), N x⟫_ℝ • N x)
  rw [Finset.sum_congr rfl fun k _ => e k]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_coord]
  simp only [innerSL_apply_apply, real_inner_self_eq_norm_sq, hN1, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  have := mul_nonneg (neg_nonneg.2 (hψd (‖x‖ ^ 2))) (sq_nonneg ⟪x, N x⟫_ℝ)
  nlinarith

theorem G_mono {n : ℕ} (hn : 1 ≤ n) {M : Set (EuclideanSpace ℝ (Fin (n+1)))} (hM : IsClosed M)
    [IsFiniteMeasureOnCompacts ((Measure.hausdorffMeasure (n:ℝ) :
      Measure (EuclideanSpace ℝ (Fin (n+1)))).restrict M)]
    (N : EuclideanSpace ℝ (Fin (n+1)) → EuclideanSpace ℝ (Fin (n+1)))
    (hN : ∀ x ∈ M, Good M x (N x)) (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 1 ψ) (hψd : ∀ s, deriv ψ s ≤ 0)
    (hψp : ∀ s, 0 ≤ ψ s) (hψ0 : ∀ s, 1 ≤ s → ψ s = 0) :
    AntitoneOn (fun l : ℝ => l ^ n *
      (∫ x in M, ψ (l * ‖x‖ ^ 2) ∂(Measure.hausdorffMeasure (n:ℝ))) ^ 2) (Set.Ioi 0) := by
  have hψ0' : ∀ s, 1 < s → deriv ψ s = 0 := by
    intro s hs
    have : ψ =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [lt_mem_nhds hs] with t ht using hψ0 t ht.le
    rw [this.deriv_eq]; simp
  have hψc : Continuous (deriv ψ) := hψ.continuous_deriv (by norm_num)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0:ℝ) 1) hψc.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
  have hout : ∀ (r : ℝ) (x : EuclideanSpace ℝ (Fin (n+1))), 0 ≤ r → x ∉ Metric.closedBall 0 r →
      r ^ 2 < ‖x‖ ^ 2 := by
    intro r x hr hx
    have : r < ‖x‖ := by simpa using hx
    exact pow_lt_pow_left₀ this hr (by norm_num)
  set G : ℝ → ℝ := fun l => ∫ x in M, ψ (l * ‖x‖ ^ 2) ∂(Measure.hausdorffMeasure (n:ℝ)) with hG
  have hψct := hψ.continuous
  have hI : ∀ l : ℝ, 0 < l → Integrable (fun x : EuclideanSpace ℝ (Fin (n+1)) => ψ (l * ‖x‖ ^ 2))
      ((Measure.hausdorffMeasure (n:ℝ)).restrict M) := by
    intro l hl
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.intro (isCompact_closedBall 0 √(1/l)) fun x hx => ?_)
    have := hout _ x (Real.sqrt_nonneg _) hx
    rw [Real.sq_sqrt (by positivity), div_lt_iff₀ hl] at this
    exact hψ0 _ (by linarith)
  have hder : ∀ l : ℝ, 0 < l → ∃ G', HasDerivAt G G' l ∧ n * G l + 2 * (l * G') ≤ 0 := by
    intro l hl
    have h1 := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := (Measure.hausdorffMeasure (n:ℝ) : Measure (EuclideanSpace ℝ (Fin (n+1)))).restrict M)
      (F := fun (l : ℝ) (x : EuclideanSpace ℝ (Fin (n+1))) => ψ (l * ‖x‖ ^ 2))
      (F' := fun (l : ℝ) (x : EuclideanSpace ℝ (Fin (n+1))) => deriv ψ (l * ‖x‖ ^ 2) * ‖x‖ ^ 2)
      (x₀ := l) (s := Set.Ioi (l/2))
      (bound := (Metric.closedBall (0:EuclideanSpace ℝ (Fin (n+1))) √(2/l)).indicator
        fun _ => C * (2/l))
      (Ioi_mem_nhds (by linarith))
      (Eventually.of_forall fun m => (by fun_prop : Continuous _).aestronglyMeasurable)
      (hI l hl) ((by fun_prop : Continuous _).aestronglyMeasurable)
      (Eventually.of_forall fun x m hm => ?_)
      ((continuousOn_const.integrableOn_compact (isCompact_closedBall _ _)).integrable_indicator
        measurableSet_closedBall)
      (Eventually.of_forall fun x m hm => ?_)
    · refine ⟨_, h1.2, ?_⟩
      have h2 := radial_ineq hM N hN (fun s => ψ (l * s)) (hψ.comp (contDiff_const.mul contDiff_id))
        (fun s => by
          have : HasDerivAt (fun s => ψ (l * s)) (deriv ψ (l * s) * (l * 1)) s :=
            ((hψ.differentiable (by norm_num)) (l * s)).hasDerivAt.comp s
              ((hasDerivAt_id s).const_mul l)
          rw [this.deriv]
          have := hψd (l * s)
          nlinarith)
        √(1/l) (Real.sqrt_nonneg _) (fun s hs => by
          rw [Real.sq_sqrt (by positivity), div_le_iff₀ hl] at hs
          exact hψ0 _ (by linarith))
      have h3 : ∀ s, deriv (fun s => ψ (l * s)) s = l * deriv ψ (l * s) := by
        intro s
        have : HasDerivAt (fun s => ψ (l * s)) (deriv ψ (l * s) * (l * 1)) s :=
            ((hψ.differentiable (by norm_num)) (l * s)).hasDerivAt.comp s
              ((hasDerivAt_id s).const_mul l)
        rw [this.deriv]; ring
      simp only [h3] at h2
      have h4 : ∀ x : EuclideanSpace ℝ (Fin (n+1)),
          (n:ℝ) * ψ (l * ‖x‖ ^ 2) + 2 * (l * deriv ψ (l * ‖x‖ ^ 2) * ‖x‖ ^ 2) =
          (n:ℝ) * ψ (l * ‖x‖ ^ 2) + (2 * l) * (deriv ψ (l * ‖x‖ ^ 2) * ‖x‖ ^ 2) := fun x => by ring
      simp only [h4] at h2
      rw [integral_add ((hI l hl).const_mul _) (h1.1.const_mul _), integral_const_mul,
        integral_const_mul] at h2
      rw [← mul_assoc]
      exact h2
    · have hm' : l / 2 < m := hm
      have hmp : 0 < m := by linarith
      by_cases hx : x ∈ Metric.closedBall (0:EuclideanSpace ℝ (Fin (n+1))) √(2/l)
      · rw [Set.indicator_of_mem hx, norm_mul, norm_pow, norm_norm]
        have hx' : ‖x‖ ^ 2 ≤ 2 / l := by
          have h5 : ‖x‖ ≤ √(2/l) := by simpa using hx
          calc ‖x‖ ^ 2 ≤ √(2/l) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h5 2
            _ = _ := Real.sq_sqrt (by positivity)
        have h6 : ‖deriv ψ (m * ‖x‖ ^ 2)‖ ≤ C := by
          rcases le_or_gt (m * ‖x‖ ^ 2) 1 with h7 | h7
          · exact hC _ ⟨by positivity, h7⟩
          · rw [hψ0' _ h7, norm_zero]; exact hC0
        exact mul_le_mul h6 hx' (by positivity) hC0
      · rw [Set.indicator_of_notMem hx]
        have := hout _ x (Real.sqrt_nonneg _) hx
        rw [Real.sq_sqrt (by positivity), div_lt_iff₀ hl] at this
        rw [hψ0' _ (by nlinarith [sq_nonneg ‖x‖]), zero_mul, norm_zero]
    · have : HasDerivAt (fun m : ℝ => m * ‖x‖ ^ 2) (1 * ‖x‖ ^ 2) m := (hasDerivAt_id m).mul_const _
      rw [one_mul] at this
      exact ((hψ.differentiable (by norm_num)) (m * ‖x‖ ^ 2)).hasDerivAt.comp m this
  have hd2 : ∀ l : ℝ, 0 < l → ∃ D, HasDerivAt (fun l => l ^ n * (G l) ^ 2) D l ∧ D ≤ 0 := by
    intro l hl
    obtain ⟨G', h1, h2⟩ := hder l hl
    refine ⟨_, (hasDerivAt_pow n l).mul (h1.pow 2), ?_⟩
    have hGp : 0 ≤ G l := integral_nonneg fun x => hψp _
    have e : l ^ n = l ^ (n-1) * l := (pow_sub_one_mul (by omega) l).symm
    have h3 : 0 ≤ l ^ (n-1) * G l := by positivity
    have h4 := mul_nonneg h3 (neg_nonneg.2 h2)
    rw [e]
    push_cast
    norm_num
    nlinarith
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) ?_ ?_ ?_
  · intro l hl
    obtain ⟨D, h1, -⟩ := hd2 l hl
    exact h1.continuousAt.continuousWithinAt
  · intro l hl
    rw [interior_Ioi] at hl
    obtain ⟨D, h1, -⟩ := hd2 l hl
    exact h1.differentiableAt.differentiableWithinAt
  · intro l hl
    rw [interior_Ioi] at hl
    obtain ⟨D, h1, h2⟩ := hd2 l hl
    rw [h1.deriv]; exact h2

theorem real_mono {n : ℕ} (hn : 1 ≤ n) {M : Set (EuclideanSpace ℝ (Fin (n+1)))} (hM : IsClosed M)
    [IsFiniteMeasureOnCompacts ((Measure.hausdorffMeasure (n:ℝ) :
      Measure (EuclideanSpace ℝ (Fin (n+1)))).restrict M)]
    (N : EuclideanSpace ℝ (Fin (n+1)) → EuclideanSpace ℝ (Fin (n+1)))
    (hN : ∀ x ∈ M, Good M x (N x)) (K r R : ℝ) (hK : 1 < K) (hr : 0 < r) (hrR : K * r ≤ R) :
    ((K * r) ^ n)⁻¹ * ((Measure.hausdorffMeasure (n:ℝ)).restrict M).real (Metric.ball 0 r) ≤
      (R ^ n)⁻¹ * ((Measure.hausdorffMeasure (n:ℝ)).restrict M).real (Metric.ball 0 R) := by
  have hKr : 0 < K * r := by positivity
  have hR : 0 < R := hKr.trans_le hrR
  set c : ℝ := (K ^ 2)⁻¹ with hc
  have hc1 : c < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hK (by norm_num))
  have hc1' : 0 < 1 - c := by linarith
  set ψ : ℝ → ℝ := fun s => 1 - Real.smoothTransition ((s - c) / (1 - c)) with hψd
  have hψ : ContDiff ℝ 1 ψ :=
    contDiff_const.sub ((Real.smoothTransition.contDiff (n := 1)).comp
      ((contDiff_id.sub contDiff_const).div_const _))
  have hanti : Antitone ψ := by
    intro s t hst
    have : (s - c) / (1 - c) ≤ (t - c) / (1 - c) := by gcongr
    have := Real.smoothTransition.monotone this
    simp only [hψd]; linarith
  have hψp : ∀ s, 0 ≤ ψ s := fun s => by
    have := Real.smoothTransition.le_one ((s - c) / (1 - c)); simp only [hψd]; linarith
  have hψ1 : ∀ s, ψ s ≤ 1 := fun s => by
    have := Real.smoothTransition.nonneg ((s - c) / (1 - c)); simp only [hψd]; linarith
  have hψ0 : ∀ s, 1 ≤ s → ψ s = 0 := fun s hs => by
    simp only [hψd]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hc1').2 (by linarith)), sub_self]
  have hψc : ∀ s, s ≤ c → ψ s = 1 := fun s hs => by
    simp only [hψd]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hc1'.le),
      sub_zero]
  have hmono := G_mono hn hM N hN ψ hψ (fun s => hanti.deriv_nonpos) hψp hψ0
  have hψct := hψ.continuous
  set μ := (Measure.hausdorffMeasure (n:ℝ) : Measure (EuclideanSpace ℝ (Fin (n+1)))).restrict M with hμ
  have hfin : ∀ ρ : ℝ, μ (Metric.ball 0 ρ) ≠ ⊤ := fun ρ =>
    ((measure_mono Metric.ball_subset_closedBall).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne
  have hind : ∀ ρ : ℝ, Integrable ((Metric.ball (0:EuclideanSpace ℝ (Fin (n+1))) ρ).indicator
      (1 : EuclideanSpace ℝ (Fin (n+1)) → ℝ)) μ := fun ρ =>
    (integrable_indicator_iff measurableSet_ball).2 (integrableOn_const (hfin ρ))
  have hI : ∀ ρ : ℝ, 0 < ρ → (∀ x : EuclideanSpace ℝ (Fin (n+1)), x ∉ Metric.ball 0 ρ →
      ψ ((ρ ^ 2)⁻¹ * ‖x‖ ^ 2) = 0) := by
    intro ρ hρ x hx
    have h1 : ρ ≤ ‖x‖ := by simpa using hx
    apply hψ0
    rw [inv_mul_eq_div, one_le_div (by positivity)]
    exact pow_le_pow_left₀ hρ.le h1 2
  have hInt : ∀ ρ : ℝ, 0 < ρ → Integrable (fun x : EuclideanSpace ℝ (Fin (n+1)) =>
      ψ ((ρ ^ 2)⁻¹ * ‖x‖ ^ 2)) μ := by
    intro ρ hρ
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.intro (isCompact_closedBall 0 ρ) fun x hx =>
        hI ρ hρ x fun h => hx (Metric.ball_subset_closedBall h))
  have hup : ∫ x, ψ ((R ^ 2)⁻¹ * ‖x‖ ^ 2) ∂μ ≤ μ.real (Metric.ball 0 R) := by
    rw [← integral_indicator_one measurableSet_ball]
    refine integral_mono (hInt R hR) (hind R) fun x => ?_
    by_cases hx : x ∈ Metric.ball (0:EuclideanSpace ℝ (Fin (n+1))) R
    · rw [Set.indicator_of_mem hx]; exact hψ1 _
    · rw [Set.indicator_of_notMem hx]; exact (hI R hR x hx).le
  have hlo : μ.real (Metric.ball 0 r) ≤ ∫ x, ψ (((K * r) ^ 2)⁻¹ * ‖x‖ ^ 2) ∂μ := by
    rw [← integral_indicator_one measurableSet_ball]
    refine integral_mono (hind r) (hInt _ hKr) fun x => ?_
    by_cases hx : x ∈ Metric.ball (0:EuclideanSpace ℝ (Fin (n+1))) r
    · rw [Set.indicator_of_mem hx]
      have h1 : ‖x‖ < r := by simpa using hx
      refine (hψc _ ?_).ge
      have h2 : ‖x‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1.le 2
      rw [hc, mul_pow, mul_inv, mul_assoc]
      have h3 : (r ^ 2)⁻¹ * ‖x‖ ^ 2 ≤ 1 := by
        rw [inv_mul_eq_div]; exact (div_le_one (by positivity)).2 h2
      have h4 : 0 ≤ (K ^ 2)⁻¹ := by positivity
      nlinarith
    · rw [Set.indicator_of_notMem hx]; exact hψp _
  have hcmp := hmono (show (R ^ 2)⁻¹ ∈ Set.Ioi (0:ℝ) from by simp only [Set.mem_Ioi]; positivity)
    (show ((K * r) ^ 2)⁻¹ ∈ Set.Ioi (0:ℝ) from by simp only [Set.mem_Ioi]; positivity)
    (inv_anti₀ (by positivity) (pow_le_pow_left₀ hKr.le hrR 2))
  simp only at hcmp
  have e : ∀ ρ I : ℝ, ((ρ ^ 2)⁻¹) ^ n * I ^ 2 = ((ρ ^ n)⁻¹ * I) ^ 2 := by
    intro ρ I
    rw [mul_pow, inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm 2 n]
  rw [e, e] at hcmp
  have hnn : ∀ ρ : ℝ, 0 ≤ ∫ x, ψ ((ρ ^ 2)⁻¹ * ‖x‖ ^ 2) ∂μ := fun ρ => integral_nonneg fun x => hψp _
  have hfinal := (sq_le_sq₀ (mul_nonneg (by positivity) (hnn _)) (mul_nonneg (by positivity) (hnn _))).1 hcmp
  calc _ ≤ ((K * r) ^ n)⁻¹ * ∫ x, ψ (((K * r) ^ 2)⁻¹ * ‖x‖ ^ 2) ∂μ := by gcongr
    _ ≤ (R ^ n)⁻¹ * ∫ x, ψ ((R ^ 2)⁻¹ * ‖x‖ ^ 2) ∂μ := hfinal
    _ ≤ _ := by gcongr

end Mono

theorem OMA.solution : type_of% @OMA.S_mo_429829.main := by
  intro n hn M C₀ Cinf h0M hM hmin hlim _ _ hr hR
  obtain ⟨r, hrp, hr0, hrt⟩ := hr
  obtain ⟨R, hRp, hRi, hRt⟩ := hR
  have hgood : ∀ x ∈ M, ∃ N, Mono.Good M x N := by
    intro x hx
    obtain ⟨f, ⟨hf0, hiso, U, hU, h0, hf, he, hfM, hn'⟩, htr⟩ := hmin x hx
    have hL : ∀ w, ‖fderiv ℝ f 0 w‖ = ‖w‖ := fun w => by simpa using hiso.dist_eq w 0
    obtain ⟨ν, P, h1, h2, h3, h4, h5, h6⟩ := Mono.normal_exists (fderiv ℝ f 0) hL
    exact ⟨ν, f, U, P, hf0, hU, h0, hf, he, hfM, hn', hL, h1, h2, h3, h5, htr ν h2⟩
  choose! N hN using hgood
  haveI hfc : IsFiniteMeasureOnCompacts ((Measure.hausdorffMeasure (n:ℝ) :
      Measure (EuclideanSpace ℝ (Fin (n+1)))).restrict M) := by
    refine ⟨fun K hK => ?_⟩
    obtain ⟨ρ, hρ⟩ := hK.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin (n+1)))
    obtain ⟨T, hT1, hT2⟩ := ((eventually_lt_of_limsup_lt hlim).and
      (eventually_ge_atTop (max ρ 1))).exists
    have hTp : 0 < T := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hT2)
    rw [Measure.restrict_apply hK.measurableSet]
    refine (measure_mono (show K ∩ M ⊆ M ∩ Metric.ball 0 T from fun x hx =>
      ⟨hx.2, Metric.ball_subset_ball ((le_max_left _ _).trans hT2) (hρ hx.1)⟩)).trans_lt ?_
    by_contra hcon
    have htop := not_lt_top_iff.1 hcon
    unfold OMA.S_mo_429829.areaRatio at hT1
    rw [htop, ENNReal.mul_top (by simp; positivity)] at hT1
    exact lt_irrefl _ hT1
  have hratio : ∀ s : ℝ, 0 < s → OMA.S_mo_429829.areaRatio n M s = ENNReal.ofReal ((s ^ n)⁻¹ *
      ((Measure.hausdorffMeasure (n:ℝ)).restrict M).real (Metric.ball 0 s)) := by
    intro s hs
    unfold OMA.S_mo_429829.areaRatio
    rw [ENNReal.ofReal_mul (by positivity), zpow_neg, zpow_natCast, Measure.real,
      ENNReal.ofReal_toReal ((measure_mono Metric.ball_subset_closedBall).trans_lt
        (isCompact_closedBall _ _).measure_lt_top).ne,
      Measure.restrict_apply measurableSet_ball, Set.inter_comm]
  refine Mono.le_of_scale n _ _ fun K hK => ?_
  have hK' : (1:ℝ) < K := by exact_mod_cast hK
  have hKp : (0:ℝ) < K := by linarith
  refine le_of_tendsto_of_tendsto hrt (ENNReal.Tendsto.const_mul hRt
    (Or.inr (ENNReal.pow_ne_top ENNReal.coe_ne_top))) ?_
  have ev1 : ∀ᶠ k in atTop, r k < 1 / K := hr0.eventually_lt_const (by positivity)
  have ev2 : ∀ᶠ k in atTop, 1 ≤ R k := hRi.eventually_ge_atTop 1
  filter_upwards [ev1, ev2] with k h1 h2
  have hle : (K:ℝ) * r k ≤ R k := by
    rw [lt_div_iff₀ hKp] at h1; linarith
  have key := Mono.real_mono (by omega : 1 ≤ n) hM N hN K (r k) (R k) hK' (hrp k) hle
  rw [hratio _ (hrp k), hratio _ (hRp k), ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow hKp.le,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  set A := ((Measure.hausdorffMeasure (n:ℝ)).restrict M).real (Metric.ball 0 (r k))
  set B := (R k ^ n)⁻¹ * ((Measure.hausdorffMeasure (n:ℝ)).restrict M).real (Metric.ball 0 (R k)) with hB
  have hB0 : 0 ≤ B := mul_nonneg (inv_nonneg.2 (pow_nonneg (hRp k).le _)) measureReal_nonneg
  have hrk := hrp k
  have e : (r k ^ n)⁻¹ * A = K ^ n * (((K * r k) ^ n)⁻¹ * A) := by
    rw [mul_pow]; field_simp
  rw [e]
  calc _ ≤ (K:ℝ) ^ n * B := by gcongr
    _ ≤ (K:ℝ) ^ (n+1) * B := by
      refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK'.le (by omega)) hB0
