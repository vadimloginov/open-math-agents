import OMAStatements.S_mo_397016
import Mathlib

-- Problem: mo-397016
-- Upstream: https://mathoverflow.net/questions/397016
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux397016

open OMA.S_mo_397016 MeasureTheory Filter

lemma hasAP_of_dense {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D : Set X) (hD : Dense D) (C : ℝ)
    (h : ∀ F : Finset X, (↑F : Set X) ⊆ D → ∀ ε : ℝ, 0 < ε → ∃ U : X →L[ℝ] X,
      Module.Finite ℝ (LinearMap.range (U : X →ₗ[ℝ] X)) ∧ ‖U‖ ≤ C ∧
      ∀ g ∈ F, ‖g - U g‖ ≤ ε) : HasAP X := by
  intro K hK
  have key : ∀ ε : ℝ, 0 < ε → ∃ U : X →L[ℝ] X,
      Module.Finite ℝ (LinearMap.range (U : X →ₗ[ℝ] X)) ∧ ∀ f ∈ K, ‖f - U f‖ ≤ ε := by
    intro ε hε
    set C' := max C 0 with hC'
    have hC0 : 0 ≤ C' := le_max_right _ _
    set η := ε / (3 + 2 * C') with hη
    have hηpos : 0 < η := by positivity
    obtain ⟨t, -, htfin, htcov⟩ := hK.finite_cover_balls hηpos
    have hd : ∀ x : X, ∃ y ∈ D, dist x y < η := fun x => hD.exists_dist_lt x hηpos
    choose d hdD hdist using hd
    classical
    obtain ⟨U, hfin, hnorm, hU⟩ := h (htfin.toFinset.image d) (by
      intro y hy
      simp only [Finset.coe_image, Set.mem_image] at hy
      obtain ⟨x, -, rfl⟩ := hy
      exact hdD x) η hηpos
    refine ⟨U, hfin, fun f hf => ?_⟩
    have := htcov hf
    simp only [Set.mem_iUnion, Metric.mem_ball] at this
    obtain ⟨x, hxt, hfx⟩ := this
    have hg := hU (d x) (Finset.mem_image_of_mem d (htfin.mem_toFinset.mpr hxt))
    have h1 : ‖f - d x‖ ≤ 2 * η := by
      rw [← dist_eq_norm]
      have := dist_triangle f x (d x)
      have := hdist x
      linarith
    have h2 : ‖U (d x - f)‖ ≤ C' * (2 * η) := by
      calc ‖U (d x - f)‖ ≤ ‖U‖ * ‖d x - f‖ := U.le_opNorm _
        _ ≤ C' * (2 * η) := by
          rw [norm_sub_rev] 
          exact mul_le_mul (hnorm.trans (le_max_left _ _)) h1 (norm_nonneg _) hC0
    have h3 : f - U f = (f - d x) + (d x - U (d x)) + U (d x - f) := by
      rw [map_sub]; abel
    calc ‖f - U f‖ ≤ ‖f - d x‖ + ‖d x - U (d x)‖ + ‖U (d x - f)‖ := by
          rw [h3]; exact norm_add₃_le
      _ ≤ 2 * η + η + C' * (2 * η) := by linarith
      _ = ε := by rw [hη]; field_simp; ring
  have key' : ∀ n : ℕ, ∃ U : X →L[ℝ] X,
      Module.Finite ℝ (LinearMap.range (U : X →ₗ[ℝ] X)) ∧
      ∀ f ∈ K, ‖f - U f‖ ≤ 1 / ((n : ℝ) + 1) := fun n => key _ (by positivity)
  choose U hUfin hU using key'
  refine ⟨U, hUfin, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn f hf => (hU n f hf).trans (le_trans ?_ hN.le)⟩
  have : (N : ℝ) ≤ n := by exact_mod_cast hn
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

lemma bcf_hasAP (α : Type) [MetricSpace α] [CompactSpace α] :
    HasAP (BoundedContinuousFunction α ℝ) := by
  refine hasAP_of_dense Set.univ dense_univ 1 ?_
  intro F _ ε hε
  let V : α → Set α := fun x => ⋂ g ∈ F, {y | |g y - g x| < ε}
  have hVo : ∀ x, IsOpen (V x) := fun x =>
    isOpen_biInter_finset (fun g _ =>
      isOpen_lt (continuous_abs.comp (g.continuous.sub continuous_const)) continuous_const)
  have hxV : ∀ x, x ∈ V x := fun x => by simp [V, hε]
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hVo
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hxV x⟩)
  have hcov : (Set.univ : Set α) ⊆ ⋃ i : ↥t, V i := by
    intro x hx
    have := ht hx
    simp only [Set.mem_iUnion] at this ⊢
    obtain ⟨i, hi, hx⟩ := this
    exact ⟨⟨i, hi⟩, hx⟩
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i : ↥t => V i) (fun i => hVo i) hcov
  let φ : ↥t → BoundedContinuousFunction α ℝ := fun i =>
    BoundedContinuousFunction.mkOfCompact (ρ i)
  let U : BoundedContinuousFunction α ℝ →L[ℝ] BoundedContinuousFunction α ℝ :=
    ∑ i : ↥t, (BoundedContinuousFunction.evalCLM ℝ (i : α)).smulRight (φ i)
  have hUapp : ∀ f x, (U f) x = ∑ i : ↥t, f i * ρ i x := by
    intro f x
    simp [U, φ]
  have hsum : ∀ x, ∑ i : ↥t, ρ i x = 1 := fun x => by
    rw [← finsum_eq_sum_of_fintype]; exact ρ.sum_eq_one (Set.mem_univ x)
  refine ⟨U, ?_, ?_, ?_⟩
  · have hle : LinearMap.range (U : BoundedContinuousFunction α ℝ →ₗ[ℝ] BoundedContinuousFunction α ℝ) ≤ Submodule.span ℝ (Set.range φ) := by
      rintro _ ⟨f, rfl⟩
      have : U f = ∑ i : ↥t, f i • φ i := by simp [U]
      show U f ∈ _
      rw [this]
      exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨i, rfl⟩))
    have := FiniteDimensional.span_of_finite ℝ (Set.finite_range φ)
    exact Submodule.finiteDimensional_of_le hle
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun f => ?_)
    rw [one_mul, BoundedContinuousFunction.norm_le (norm_nonneg _)]
    intro x
    rw [hUapp, Real.norm_eq_abs]
    calc |∑ i : ↥t, f i * ρ i x| ≤ ∑ i : ↥t, |f i * ρ i x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ↥t, ‖f‖ * ρ i x := Finset.sum_le_sum (fun i _ => by
          rw [abs_mul, abs_of_nonneg (ρ.nonneg i x)]
          exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (ρ.nonneg i x))
      _ = ‖f‖ := by rw [← Finset.mul_sum, hsum, mul_one]
  · intro g hg
    rw [BoundedContinuousFunction.norm_le hε.le]
    intro x
    rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply, hUapp, Real.norm_eq_abs]
    have : g x - ∑ i : ↥t, g i * ρ i x = ∑ i : ↥t, (g x - g i) * ρ i x := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_one]
    rw [this]
    calc |∑ i : ↥t, (g x - g i) * ρ i x| ≤ ∑ i : ↥t, |(g x - g i) * ρ i x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ↥t, ε * ρ i x := Finset.sum_le_sum (fun i _ => by
          rw [abs_mul, abs_of_nonneg (ρ.nonneg i x)]
          by_cases h0 : ρ i x = 0
          · simp [h0]
          · have hx : x ∈ V i := hρ i (subset_tsupport _ h0)
            simp only [V, Set.mem_iInter, Set.mem_ofPred_eq] at hx
            exact mul_le_mul_of_nonneg_right (hx g hg).le (ρ.nonneg i x))
      _ = ε := by rw [← Finset.mul_sum, hsum, mul_one]

lemma coeFn_sum' {α ι : Type} [MeasurableSpace α] {μ : Measure α} {p : ENNReal}
    (s : Finset ι) (v : ι → Lp ℝ p μ) :
    ⇑(∑ i ∈ s, v i) =ᵐ[μ] fun x => ∑ i ∈ s, v i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℝ p μ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (v a) (∑ i ∈ s, v i), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

lemma lp_hasAP {α : Type} [m0 : MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (p : ENNReal) [Fact (1 ≤ p)] (hp : p ≠ ⊤) : HasAP (Lp ℝ p μ) := by
  classical
  refine hasAP_of_dense (Lp.simpleFunc ℝ p μ : Set (Lp ℝ p μ)) (Lp.simpleFunc.dense hp) 1 ?_
  intro F hF ε hε
  have hp1 : (1 : ENNReal) ≤ p := Fact.out
  have hs : ∀ g : ↥F, ∃ s : SimpleFunc α ℝ, (s : α → ℝ) =ᵐ[μ] ((g : Lp ℝ p μ) : α → ℝ) :=
    fun g => ⟨Lp.simpleFunc.toSimpleFunc ⟨g, hF g.2⟩, Lp.simpleFunc.toSimpleFunc_eq_toFun _⟩
  choose s hs using hs
  let G : α → (↥F → ℝ) := fun x g => s g x
  have hG : Measurable G := measurable_pi_iff.mpr (fun g => (s g).measurable)
  have hY : (Set.range G).Finite := by
    refine (Set.Finite.pi (fun g : ↥F => (s g).finite_range)).subset ?_
    rintro _ ⟨x, rfl⟩
    exact fun g _ => ⟨x, rfl⟩
  let Y : Finset (↥F → ℝ) := hY.toFinset
  have hA : ∀ y : ↥F → ℝ, MeasurableSet (G ⁻¹' {y}) := fun y => hG (measurableSet_singleton y)
  let e : (↥F → ℝ) → Lp ℝ p μ := fun y =>
    indicatorConstLp p (hA y) (measure_ne_top μ _) (1 : ℝ)
  have hint : ∀ f : Lp ℝ p μ, Integrable f μ := fun f => (Lp.memLp f).integrable hp1
  let m : MeasurableSpace α := MeasurableSpace.comap G inferInstance
  have hm : m ≤ m0 := hG.comap_le
  have hmem : ∀ f : Lp ℝ p μ, MemLp (μ[f | m]) p μ := fun f => (Lp.memLp f).condExp hp1
  let L : Lp ℝ p μ →ₗ[ℝ] Lp ℝ p μ :=
    { toFun := fun f => (hmem f).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _
          ((condExp_congr_ae (Lp.coeFn_add f g)).trans (condExp_add (hint f) (hint g) m))
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _
          ((condExp_congr_ae (Lp.coeFn_smul c f)).trans (condExp_smul c f m)) }
  have hLapp : ∀ f, L f = (hmem f).toLp _ := fun f => rfl
  have hLb : ∀ f, ‖L f‖ ≤ 1 * ‖f‖ := fun f => by
    rw [one_mul, hLapp, Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_condExp_le_eLpNorm _ hp1)
  let U : Lp ℝ p μ →L[ℝ] Lp ℝ p μ := L.mkContinuous 1 hLb
  have hUapp : ∀ f, U f = (hmem f).toLp _ := fun f => rfl
  refine ⟨U, ?_, LinearMap.mkContinuous_norm_le _ zero_le_one _, ?_⟩
  · -- finite rank
    have hle : LinearMap.range (U : Lp ℝ p μ →ₗ[ℝ] Lp ℝ p μ) ≤ Submodule.span ℝ (e '' (Y : Set (↥F → ℝ))) := by
      rintro _ ⟨f, rfl⟩
      show U f ∈ _
      set h : α → ℝ := μ[f | m] with hh
      have hmeas : Measurable[m] h := (stronglyMeasurable_condExp (m := m)).measurable
      have hconst : ∀ x x', G x = G x' → h x = h x' := by
        intro x x' hxx
        have h1 : MeasurableSet[m] (h ⁻¹' {h x}) := hmeas (measurableSet_singleton (h x))
        obtain ⟨S, -, hS⟩ := MeasurableSpace.measurableSet_comap.mp h1
        have hx : x ∈ G ⁻¹' S := by rw [hS]; rfl
        have hx' : x' ∈ G ⁻¹' S := by
          show G x' ∈ S
          rw [← hxx]; exact hx
        rw [hS] at hx'
        exact hx'.symm
      let c : (↥F → ℝ) → ℝ := fun y => if hy : ∃ x, G x = y then h hy.choose else 0
      have hc : ∀ x, h x = c (G x) := fun x => by
        have hy : ∃ x', G x' = G x := ⟨x, rfl⟩
        simp only [c, dif_pos hy]
        exact (hconst _ _ hy.choose_spec).symm
      have hUf : U f = ∑ y ∈ Y, c y • e y := by
        refine Lp.ext ?_
        have h1 : ⇑(U f) =ᵐ[μ] h := by rw [hUapp]; exact MemLp.coeFn_toLp _
        have h2 := @coeFn_sum' α _ m0 μ p Y (fun y => c y • e y)
        have h3 : ∀ᵐ x ∂μ, ∀ y ∈ Y, (c y • e y) x = c y * (G ⁻¹' {y}).indicator (fun _ => (1 : ℝ)) x := by
          rw [eventually_all_finset]
          intro y _
          filter_upwards [Lp.coeFn_smul (c y) (e y),
            indicatorConstLp_coeFn (p := p) (hs := hA y) (hμs := measure_ne_top μ _) (c := (1 : ℝ))] with x h4 h5
          rw [h4, Pi.smul_apply, h5, smul_eq_mul]
        filter_upwards [h1, h2, h3] with x h1 h2 h3
        rw [h1, h2, Finset.sum_congr rfl h3, hc x]
        rw [Finset.sum_eq_single (G x)]
        · simp
        · intro y _ hy
          have : x ∉ G ⁻¹' {y} := fun hx => hy (Eq.symm hx)
          simp [Set.indicator_of_notMem this]
        · intro hx
          exact absurd (hY.mem_toFinset.mpr ⟨x, rfl⟩) hx
      rw [hUf]
      exact Submodule.sum_mem _ (fun y hy => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨y, hy, rfl⟩))
    have := FiniteDimensional.span_of_finite ℝ ((Y.finite_toSet).image e)
    exact Submodule.finiteDimensional_of_le hle
  · intro g hg
    have hmeas : Measurable[m] (s ⟨g, hg⟩) :=
      (measurable_pi_apply (⟨g, hg⟩ : ↥F)).comp (comap_measurable G)
    have hsm : StronglyMeasurable[m] (s ⟨g, hg⟩) := hmeas.stronglyMeasurable
    have hsi : Integrable (s ⟨g, hg⟩) μ := (hint g).congr (hs ⟨g, hg⟩).symm
    have h1 : μ[(g : α → ℝ) | m] =ᵐ[μ] s ⟨g, hg⟩ :=
      (condExp_congr_ae (hs ⟨g, hg⟩).symm).trans
        (EventuallyEq.of_eq (condExp_of_stronglyMeasurable hm hsm hsi))
    have h2 : U g = g := by
      rw [hUapp]
      exact Lp.ext ((MemLp.coeFn_toLp _).trans (h1.trans (hs ⟨g, hg⟩)))
    rw [h2, sub_self, norm_zero]
    exact hε.le

end OMA.Aux397016

theorem OMA.solution : type_of% @OMA.S_mo_397016.main := by
  intro d Ω hΩ hb
  refine ⟨?_, ?_⟩
  · have : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hb.isCompact_closure
    exact OMA.Aux397016.bcf_hasAP _
  · intro p _ hp
    have : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict Ω) :=
      ⟨by rw [MeasureTheory.Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
    exact OMA.Aux397016.lp_hasAP _ p hp
