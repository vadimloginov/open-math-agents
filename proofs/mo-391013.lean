import OMAStatements.S_mo_391013
import Mathlib

-- Problem: mo-391013
-- Upstream: https://mathoverflow.net/questions/391013
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory

namespace Mo391013

noncomputable section

/-- The group `ℚ₂ ⋊ ℤ`, where `1 : ℤ` acts by multiplication by `2`. -/
def A : Type := ℚ_[2] × ℤ

instance : TopologicalSpace A := inferInstanceAs (TopologicalSpace (ℚ_[2] × ℤ))
instance : T2Space A := inferInstanceAs (T2Space (ℚ_[2] × ℤ))
instance : LocallyCompactSpace A := inferInstanceAs (LocallyCompactSpace (ℚ_[2] × ℤ))
instance : TotallyDisconnectedSpace A := inferInstanceAs (TotallyDisconnectedSpace (ℚ_[2] × ℤ))
instance : MeasurableSpace A := borel A
instance : BorelSpace A := ⟨rfl⟩

lemma two_ne : (2 : ℚ_[2]) ≠ 0 := two_ne_zero

noncomputable instance : Group A where
  mul x y := (x.1 + 2 ^ x.2 * y.1, x.2 + y.2)
  one := (0, 0)
  inv x := (-(2 ^ (-x.2) * x.1), -x.2)
  mul_assoc x y z := by
    refine Prod.ext ?_ ?_
    · change (x.1 + 2 ^ x.2 * y.1) + 2 ^ (x.2 + y.2) * z.1 = x.1 + 2 ^ x.2 * (y.1 + 2 ^ y.2 * z.1)
      rw [zpow_add₀ two_ne]; ring
    · exact add_assoc _ _ _
  one_mul x := by
    refine Prod.ext ?_ ?_
    · change (0 : ℚ_[2]) + 2 ^ (0 : ℤ) * x.1 = x.1
      simp
    · exact zero_add _
  mul_one x := by
    refine Prod.ext ?_ ?_
    · change x.1 + 2 ^ x.2 * (0 : ℚ_[2]) = x.1
      simp
    · exact add_zero _
  inv_mul_cancel x := by
    refine Prod.ext ?_ ?_
    · change -(2 ^ (-x.2) * x.1) + 2 ^ (-x.2) * x.1 = (0 : ℚ_[2])
      ring
    · exact neg_add_cancel _

lemma cont_zpow : Continuous (fun n : ℤ => (2 : ℚ_[2]) ^ n) := continuous_of_discreteTopology

instance : IsTopologicalGroup A where
  continuous_mul := by
    change Continuous (fun p : (ℚ_[2] × ℤ) × (ℚ_[2] × ℤ) =>
      ((p.1.1 + 2 ^ p.1.2 * p.2.1, p.1.2 + p.2.2) : ℚ_[2] × ℤ))
    have := cont_zpow.comp (continuous_snd.comp
      (continuous_fst : Continuous (fun p : (ℚ_[2] × ℤ) × (ℚ_[2] × ℤ) => p.1)))
    simp only [Function.comp_def] at this
    fun_prop
  continuous_inv := by
    change Continuous (fun p : ℚ_[2] × ℤ => ((-(2 ^ (-p.2) * p.1), -p.2) : ℚ_[2] × ℤ))
    have := cont_zpow.comp (continuous_neg.comp
      (continuous_snd : Continuous (fun p : ℚ_[2] × ℤ => p.2)))
    simp only [Function.comp_def] at this
    fun_prop

def K : Set A := (Metric.closedBall (0 : ℚ_[2]) 1 ×ˢ ({0} : Set ℤ) : Set (ℚ_[2] × ℤ))

lemma K_compact : IsCompact K :=
  IsCompact.prod (isCompact_closedBall (0 : ℚ_[2]) 1) isCompact_singleton

lemma K_open : IsOpen K :=
  IsOpen.prod (IsUltrametricDist.isOpen_closedBall (0 : ℚ_[2]) one_ne_zero) (isOpen_discrete _)

lemma mem_K (x : A) : x ∈ K ↔ ‖x.1‖ ≤ 1 ∧ x.2 = 0 := by
  change (x.1 ∈ Metric.closedBall (0 : ℚ_[2]) 1 ∧ x.2 ∈ ({0} : Set ℤ)) ↔ _
  simp

noncomputable def k : A → ℝ := K.indicator (fun _ => 1)

lemma k_lc : IsLocallyConstant k := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  by_cases hx : x ∈ K
  · exact ⟨K, K_open, hx, fun y hy => by
      unfold k; rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy]⟩
  · exact ⟨Kᶜ, K_compact.isClosed.isOpen_compl, hx, fun y hy => by
      unfold k; rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hy]⟩

lemma k_cs : HasCompactSupport k :=
  HasCompactSupport.intro K_compact (fun _ hx => Set.indicator_of_notMem hx _)

def t : A := ((0 : ℚ_[2]), (1 : ℤ))

lemma conj_fst (x : A) : (t⁻¹ * x * t).1 = 2⁻¹ * x.1 := by
  change (-(2 ^ (-(1 : ℤ)) * (0 : ℚ_[2])) + 2 ^ (-(1 : ℤ)) * x.1) + 2 ^ (-(1 : ℤ) + x.2) * (0 : ℚ_[2]) = _
  simp

lemma conj_snd (x : A) : (t⁻¹ * x * t).2 = x.2 := by
  change (-(1 : ℤ) + x.2) + 1 = x.2
  ring

lemma norm_half : ‖(2⁻¹ : ℚ_[2])‖ = 2 := by
  have := Padic.norm_p (p := 2)
  rw [norm_inv]
  norm_num at this ⊢
  rw [this]; norm_num

lemma k_conj_le (x : A) : k (t⁻¹ * x * t) ≤ k x := by
  unfold k
  by_cases h : t⁻¹ * x * t ∈ K
  · have hx : x ∈ K := by
      rw [mem_K, conj_fst, conj_snd, norm_mul, norm_half] at h
      rw [mem_K]
      exact ⟨by linarith [h.1, norm_nonneg x.1], h.2⟩
    rw [Set.indicator_of_mem h, Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem h]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

def e : A := ((1 : ℚ_[2]), (0 : ℤ))

lemma k_e : k e = 1 := by
  apply Set.indicator_of_mem
  rw [mem_K]
  exact ⟨by change ‖(1 : ℚ_[2])‖ ≤ 1; simp, rfl⟩

lemma k_conj_e : k (t⁻¹ * e * t) = 0 := by
  apply Set.indicator_of_notMem
  rw [mem_K, conj_fst, norm_mul, norm_half]
  change ¬ (2 * ‖(1 : ℚ_[2])‖ ≤ 1 ∧ _)
  simp

abbrev H : Subgroup A := ⊤

lemma H_closed : IsClosed (H : Set A) := by simp

lemma emb : Topology.IsClosedEmbedding (Subtype.val : H → A) := H_closed.isClosedEmbedding_subtypeVal

instance : LocallyCompactSpace H := emb.locallyCompactSpace

lemma res_cont (f : OMA.S_mo_391013.Hecke A) : Continuous (fun h : H => f (h : A)) :=
  f.2.1.continuous.comp continuous_subtype_val

lemma res_cs (f : OMA.S_mo_391013.Hecke A) : HasCompactSupport (fun h : H => f (h : A)) :=
  f.2.2.comp_isClosedEmbedding emb

variable (μ : Measure H) [μ.IsHaarMeasure]

lemma res_int (f : OMA.S_mo_391013.Hecke A) : Integrable (fun h : H => f (h : A)) μ :=
  (res_cont f).integrable_of_hasCompactSupport (res_cs f)

noncomputable def I : OMA.S_mo_391013.Hecke A →ₗ[ℂ] ℂ where
  toFun f := ∫ h : H, f (h : A) ∂μ
  map_add' f g := integral_add (res_int μ f) (res_int μ g)
  map_smul' c f := integral_const_mul c _

noncomputable def B : OMA.S_mo_391013.Hecke A →ₗ[ℂ] ℂ →ₗ[ℂ] ℂ :=
  (LinearMap.mul ℂ ℂ).comp (I μ)

lemma B_apply (f : OMA.S_mo_391013.Hecke A) (w : ℂ) : B μ f w = (∫ h : H, f (h : A) ∂μ) * w := rfl

lemma integrated_one (φ : OMA.S_mo_391013.Hecke H) (w : ℂ) :
    OMA.S_mo_391013.integrated μ (1 : H →* (ℂ →ₗ[ℂ] ℂ)) φ w = (∫ h, φ h ∂μ) * w := by
  classical
  unfold OMA.S_mo_391013.integrated
  rw [finsum_eq_single _ w]
  · simp
  · intro v hv
    simp [hv.symm]

lemma B_balanced : OMA.S_mo_391013.IsBalanced μ (1 : H →* (ℂ →ₗ[ℂ] ℂ)) (B μ) := by
  intro φ f r w hr
  rw [B_apply, B_apply, integrated_one, ← mul_assoc]
  congr 1
  simp only [hr, OMA.S_mo_391013.rightAction]
  have hφ := φ.2.1.continuous
  have hf := res_cont f
  rw [integral_integral_swap_of_hasCompactSupport (f := fun g h : H => φ h * f ((h : A) * (g : A)))]
  · have : ∀ h : H, ∫ g : H, φ h * f ((h : A) * (g : A)) ∂μ = φ h * ∫ g : H, f (g : A) ∂μ := by
      intro h
      rw [integral_const_mul]
      congr 1
      exact integral_mul_left_eq_self (μ := μ) (fun g : H => f (g : A)) h
    simp only [this]
    rw [integral_mul_const, mul_comm]
  · exact (hφ.comp continuous_snd).mul (hf.comp (continuous_snd.mul continuous_fst))
  · have hc : IsCompact (Set.image (fun p : H × H => (p.1⁻¹ * p.2, p.1))
        (tsupport φ.1 ×ˢ tsupport (fun h : H => f (h : A)))) :=
      (IsCompact.prod φ.2.2 (res_cs f)).image (by fun_prop)
    refine HasCompactSupport.intro hc ?_
    rintro ⟨g, h⟩ hn
    by_contra h0
    apply hn
    have h1 := left_ne_zero_of_mul h0
    have h2 := right_ne_zero_of_mul h0
    exact ⟨(h, h * g), ⟨subset_tsupport _ h1,
      subset_tsupport (fun h : H => f (h : A)) h2⟩, by simp⟩

noncomputable def F : OMA.S_mo_391013.Hecke A :=
  ⟨fun x => (k x : ℂ), k_lc.comp (fun x : ℝ => (x : ℂ)), k_cs.comp_left Complex.ofReal_zero⟩

noncomputable def R : OMA.S_mo_391013.Hecke A :=
  ⟨fun x => (k (x * t) : ℂ), (k_lc.comp (fun x : ℝ => (x : ℂ))).comp_continuous (continuous_mul_const t),
    (k_cs.comp_left Complex.ofReal_zero).comp_homeomorph (Homeomorph.mulRight t)⟩

lemma int_ne : (∫ h : H, R (h : A) ∂μ) ≠ ∫ h : H, F (h : A) ∂μ := by
  intro heq
  let s : H := ⟨t⁻¹, trivial⟩
  have e1 : (∫ h : H, R (h : A) ∂μ) = ∫ h : H, ((k (t⁻¹ * h * t) : ℝ) : ℂ) ∂μ :=
    (integral_mul_left_eq_self (μ := μ) (fun g : H => R (g : A)) s).symm
  have e2 : (∫ h : H, F (h : A) ∂μ) = ∫ h : H, ((k h : ℝ) : ℂ) ∂μ := rfl
  rw [e1, e2, integral_complex_ofReal, integral_complex_ofReal, Complex.ofReal_inj] at heq
  have c1 : Continuous (fun h : H => k (h : A)) := k_lc.continuous.comp continuous_subtype_val
  have s1 : HasCompactSupport (fun h : H => k (h : A)) := k_cs.comp_isClosedEmbedding emb
  have c2 : Continuous (fun h : H => k (t⁻¹ * h * t)) := k_lc.continuous.comp (by fun_prop)
  have s2 : HasCompactSupport (fun h : H => k (t⁻¹ * h * t)) :=
    (k_cs.comp_homeomorph ((Homeomorph.mulLeft t⁻¹).trans (Homeomorph.mulRight t))).comp_isClosedEmbedding emb
  have hp : 0 < ∫ h : H, (k (h : A) - k (t⁻¹ * h * t)) ∂μ := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (⟨e, trivial⟩ : H))
      (c1.sub c2) (s1.sub s2) (fun h => sub_nonneg.2 (k_conj_le _)) ?_
    change k e - k (t⁻¹ * e * t) ≠ 0
    rw [k_e, k_conj_e]; norm_num
  rw [integral_sub (c1.integrable_of_hasCompactSupport s1) (c2.integrable_of_hasCompactSupport s2)] at hp
  linarith

lemma smooth_one : OMA.S_mo_391013.Smooth H (1 : H →* (ℂ →ₗ[ℂ] ℂ)) := by
  intro w
  let KA : OpenSubgroup A :=
    { carrier := K
      one_mem' := by
        change (1 : A) ∈ K
        rw [mem_K]; exact ⟨by change ‖(0 : ℚ_[2])‖ ≤ 1; simp, rfl⟩
      mul_mem' := by
        intro a b ha hb
        rw [mem_K] at ha hb ⊢
        refine ⟨?_, ?_⟩
        · change ‖a.1 + 2 ^ a.2 * b.1‖ ≤ 1
          rw [ha.2, zpow_zero, one_mul]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha.1 hb.1)
        · change a.2 + b.2 = 0
          rw [ha.2, hb.2]; rfl
      inv_mem' := by
        intro a ha
        change a ∈ K at ha
        change a⁻¹ ∈ K
        rw [mem_K] at ha ⊢
        refine ⟨?_, ?_⟩
        · change ‖-(2 ^ (-a.2) * a.1)‖ ≤ 1
          rw [ha.2]; simpa using ha.1
        · change -a.2 = 0
          rw [ha.2]; rfl
      isOpen' := K_open }
  refine ⟨KA.comap H.subtype continuous_subtype_val, ?_, fun _ => rfl⟩
  exact emb.isCompact_preimage K_compact

lemma no_comparison (C : OMA.S_mo_391013.Comparison μ (1 : H →* (ℂ →ₗ[ℂ] ℂ))) : False := by
  obtain ⟨L, hL, -⟩ := C.universal ℂ (B μ) (B_balanced μ)
  have hconst : ∀ g, C.generate F 1 g = C.generate F 1 1 := by
    intro g
    have hm : C.generate F 1 ∈ (OMA.S_mo_391013.pureSpan C.generate : Set (A → ℂ)) :=
      Submodule.subset_span ⟨F, 1, rfl⟩
    rw [C.range_eq] at hm
    have := hm.1 ⟨g, trivial⟩ 1
    simpa using this
  have hgen : C.generate R 1 = C.generate F 1 := by
    funext g
    rw [C.equivariant t F R 1 (fun _ => rfl) g, hconst, hconst g]
  have h1 := hL R 1
  have h2 := hL F 1
  have h3 : OMA.S_mo_391013.generator C.generate R 1 = OMA.S_mo_391013.generator C.generate F 1 :=
    Subtype.ext hgen
  rw [h3, h2, B_apply, B_apply, mul_one, mul_one] at h1
  exact int_ne μ h1.symm

end

end Mo391013

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_391013.main) := by
  intro h
  obtain ⟨C, -⟩ := h Mo391013.A Mo391013.H Mo391013.H_closed Measure.haar
    (Measure.haar : Measure Mo391013.H)
  exact Mo391013.no_comparison _ (C ℂ 1 Mo391013.smooth_one)
