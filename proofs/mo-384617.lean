import OMAStatements.S_mo_384617
import Mathlib
-- ID: mo-384617
-- Model: unknown
-- SHA: 4959691301938946abdfd641e4f0c7ec5c9c71cb
-- UTC: 2026-12-23T17:27:09Z
open MeasureTheory Measure Filter Set OMA.S_mo_384617
open Bundle Manifold
open scoped Manifold ContDiff Pointwise Topology ComplexConjugate

set_option maxHeartbeats 4000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_384617.main) := by
  intro main
  have lemma1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [Nontrivial E] [LocallyCompactSpace E] [MeasurableSpace E] [BorelSpace E]
      (μ : Measure E) [μ.IsAddHaarMeasure] [μ.InnerRegular] :
      ∃ u : E → ℂ, (∀ x, ‖u x‖ = 1) ∧
        ∀ g : E → ℂ, AEMeasurable g μ → AEMeasurable (fun x => u x * g x) μ →
        ∀ᵐ x ∂μ, g x = 0 := by
    letI := NormedSpace.restrictScalars ℚ ℝ E
    obtain ⟨v,hv⟩ := exists_ne (0 : E)
    obtain ⟨L,hL⟩ := Module.Projective.exists_dual_eq_one ℚ hv
    let a := fun q : ℚ => (q : ℂ) + Complex.I
    have ha : ∀ q, a q ≠ 0 := by
      intro q h
      simpa [a] using congrArg Complex.im h
    let b := fun q => a q / conj (a q)
    have hb : Function.Injective b := by
      intro q r h
      have H := (div_eq_div_iff (by simpa using ha q : conj (a q) ≠ 0)
        (by simpa using ha r : conj (a r) ≠ 0)).mp h
      have hi := congrArg Complex.im H
      simp [a, Complex.mul_im] at hi
      have : (q : ℝ) = r := by linarith
      exact_mod_cast this
    refine ⟨fun x => b (L x), fun x => ?_, ?_⟩
    · simp [b, norm_div, div_self (norm_ne_zero_iff.mpr (ha _))]
    intro g hg h
    let f := fun x => b (L x) * g x / g x
    have hf : AEMeasurable f μ := h.div hg
    have hz : ∀ q : ℚ, ∀ᵐ x ∂μ, f x ≠ b q := by
      intro q
      have hn := hf.nullMeasurableSet_preimage (measurableSet_singleton (b q))
      obtain ⟨s,hs,hms,he⟩ := hn.exists_measurable_subset_ae_eq
      have hsL : ∀ x ∈ s, L x = q := by
        intro x hx
        have hh : b (L x) * g x / g x = b q := hs hx
        by_cases h0 : g x = 0
        · rw [h0,mul_zero,zero_div] at hh
          exact False.elim ((div_ne_zero (ha q) (by simpa using ha q : conj (a q) ≠ 0)) hh.symm)
        exact hb ((mul_div_cancel_right₀ _ h0).symm.trans hh)
      have hzero : μ s = 0 := by
        by_contra hpos
        have hn := Measure.sub_mem_nhds_zero_of_addHaar_pos μ s hms (pos_of_ne_zero hpos)
        have ht : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) • v) atTop (𝓝 0) := by
          simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const v
        obtain ⟨n,hn'⟩ := (ht.eventually (show ∀ᶠ z in 𝓝 (0 : E), z ∈ s - s from hn)).exists
        obtain ⟨x,hx,y,hy,heq⟩ := Set.mem_sub.mp hn'
        have hxy := congrArg L heq
        rw [map_sub,hsL x hx,hsL y hy,sub_self] at hxy
        have hrat : (1 / ((n : ℝ) + 1)) • v = (1 / ((n : ℚ) + 1)) • v := by
          rw [← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one]
        rw [hrat, map_smul,hL,smul_eq_mul,mul_one] at hxy
        exact (by positivity : (1 / ((n : ℚ) + 1)) ≠ 0) hxy.symm
      filter_upwards [he, ae_iff.mpr (show μ {x | ¬ x ∉ s} = 0 by simpa using hzero)] with x heq hx
      intro hfx
      apply hx
      change s x
      rw [heq]
      exact hfx
    filter_upwards [ae_all_iff.mpr hz] with x hx
    by_contra h0
    exact hx (L x) (mul_div_cancel_right₀ _ h0)
  have lemma2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [Nontrivial E] [LocallyCompactSpace E] [MeasurableSpace E] [BorelSpace E]
      (μ : Measure E) [μ.IsAddHaarMeasure] [μ.InnerRegular] [SFinite μ] :
      ∃ u : E → ℂ, (∀ x, ‖u x‖ = 1) ∧
        (∀ a b : ℝ, ∀ K : Set E, IsCompact K →
          IntegrableOn (fun z : ℝ × E => ‖u z.2‖ ^ 2)
            (Icc a b ×ˢ K) (volume.prod μ)) ∧
        (∀ g : ℝ × E → ℂ, (∀ t, AEMeasurable (fun x => g (t,x)) μ) →
          ∫ z : ℝ × E, u z.2 * g z ∂(volume.prod μ) = 0) ∧
        ¬ ∃ f : ℝ × E → ℂ, ContinuousOn f (Ioi 0 ×ˢ univ) ∧
          ∀ᵐ z ∂((volume.restrict (Ioi (0 : ℝ))).prod μ), f z = u z.2 := by
    obtain ⟨u,hu,h⟩ := lemma1 μ
    refine ⟨u,hu,?_,?_,?_⟩
    · intro a b K hK
      simp only [hu,one_pow]
      exact integrableOn_const ((isCompact_Icc.prod hK).measure_lt_top).ne
    · intro g hg
      by_cases hi : Integrable (fun z : ℝ × E => u z.2 * g z) (volume.prod μ)
      · rw [integral_prod _ hi]
        apply integral_eq_zero_of_ae
        filter_upwards [hi.prod_right_ae] with t ht
        apply integral_eq_zero_of_ae
        filter_upwards [h _ (hg t) ht.aemeasurable] with x hx
        exact mul_eq_zero_of_right _ hx
      · exact integral_undef hi
    · rintro ⟨f,hf,he⟩
      haveI : NeZero ((volume : Measure ℝ).restrict (Ioi 0)) :=
        ⟨mt Measure.restrict_eq_zero.mp (isOpen_Ioi.measure_pos volume Set.nonempty_Ioi).ne'⟩
      obtain ⟨t,ht,ht'⟩ := ((ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))).and
        (Measure.ae_ae_of_ae_prod he)).exists
      have hc : Continuous (fun x => f (t,x)) :=
        hf.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨ht,mem_univ _⟩)
      have hm : AEMeasurable u μ := hc.aemeasurable.congr ht'
      obtain ⟨x,hx⟩ := (h (fun _ => 1) aemeasurable_const (by simpa using hm)).exists
      exact one_ne_zero hx
  have lemma3
      (lc : ∀ p : (Euc 1), TangentSpace (𝓡 1) p → (∀ q : (Euc 1), TangentSpace (𝓡 1) q) →
        TangentSpace (𝓡 1) p)
      (H Hstar : ((Euc 1) → (Fib 1)) → (Euc 1) → (Fib 1))
      (hlc : IsLeviCivita 1 (Euc 1) lc)
      (hH : IsGeneralizedLaplacian 1 1 (Euc 1) lc (Bundle.Trivial (Euc 1) (Fib 1)) (fun _ : (Euc 1) => LinearMap.flip (innerₛₗ ℂ (E := (Fib 1)))) H Hstar) :
      False := by
  
    have sec : ∀ s : (Euc 1) → (Fib 1), IsSmoothSec 1 1 (Euc 1) (Bundle.Trivial (Euc 1) (Fib 1)) s ↔ ContDiff ℝ ∞ s := by
      intro s
      rw [← contMDiff_iff_contDiff]
      exact forall_congr' (fun x => contMDiffAt_section (s := (show ∀ p, (Bundle.Trivial (Euc 1) (Fib 1)) p from s)) x)
    have herm : IsSmoothHermitian 1 1 (Euc 1) (Bundle.Trivial (Euc 1) (Fib 1)) (fun _ : (Euc 1) => LinearMap.flip (innerₛₗ ℂ (E := (Fib 1)))) := by
      refine ⟨fun p u v => inner_conj_symm (𝕜 := ℂ) (show (Fib 1) from u) (show (Fib 1) from v), fun p u => inner_self_nonneg (𝕜 := ℂ) (x := (show (Fib 1) from u)),
        fun p u hu => ?_, ?_⟩
      · change (inner ℂ (show (Fib 1) from u) u).re = 0 at hu
        change (show (Fib 1) from u) = 0
        have hu := (inner_self_eq_norm_sq (𝕜 := ℂ) (show (Fib 1) from u)).symm.trans hu
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hu)
      · intro s t hs ht
        exact contMDiff_iff_contDiff.mpr (((sec t).mp ht).inner ℂ ((sec s).mp hs))
    let μ : Measure (Euc 1) := Measure.hausdorffMeasure (↑(1 : ℕ) : ℝ)
    haveI : μ.IsAddHaarMeasure := by
      have e : (1 : ℕ) = Module.finrank ℝ (Euc 1) := by simp [Euc]
      change IsAddHaarMeasure (G := (Euc 1)) (Measure.hausdorffMeasure (↑(1 : ℕ) : ℝ))
      rw [show (↑(1 : ℕ) : ℝ) = ↑(Module.finrank ℝ (Euc 1)) by exact_mod_cast e]
      infer_instance
    obtain ⟨u,hu,hL,hint,hno⟩ := lemma2 μ
    let v : (Fib 1) := EuclideanSpace.single 0 1
    have hv : ‖v‖ = 1 := by simp [v]
    let w := fun (_ : ℝ) (x : (Euc 1)) => u x • v
    have reg : ∀ φ : ℝ → (Euc 1) → (Fib 1), IsSmoothTimeSec 1 1 (Euc 1) (Bundle.Trivial (Euc 1) (Fib 1)) φ →
        ∀ z ∈ Ioi (0 : ℝ) ×ˢ (univ : Set (Euc 1)),
          ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ,(Fib 1)) ∞ (Function.uncurry φ) z := by
      intro φ hφ z hz
      exact (contMDiffAt_totalSpace.mp ((hφ z hz).contMDiffAt
        ((isOpen_Ioi.prod isOpen_univ).mem_nhds hz))).2
    obtain ⟨f,hf,he⟩ := main 1 (Euc 1) 1 (Bundle.Trivial (Euc 1) (Fib 1)) (fun _ : (Euc 1) => LinearMap.flip (innerₛₗ ℂ (E := (Fib 1)))) lc H Hstar w le_rfl le_rfl herm hlc hH
      (by
        intro a b K _ _ hK
        change IntegrableOn (fun z : ℝ × (Euc 1) => (Real.sqrt (inner ℂ (w z.1 z.2) (w z.1 z.2)).re)^2)
          (Icc a b ×ˢ K) (volume.prod μ)
        simpa [w, inner_self_eq_norm_sq_to_K, norm_smul, hu, hv] using hL a b K hK)
      (by
        intro φ hφ _ hs
        have ht : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) 𝓘(ℝ,(Fib 1)) ∞ (Function.uncurry φ) := by
          intro z
          by_cases hz : z ∈ Ioi (0 : ℝ) ×ˢ (univ : Set (Euc 1))
          · exact reg φ hφ z hz
          apply (contMDiffAt_const (c := (0 : (Fib 1)))).congr_of_eventuallyEq
          filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (mt (@hs z) hz)] with y hy
          exact by_contra fun h => hy (subset_closure h)
        have hd : Measurable (fun z : (Euc 1) × ℝ => deriv (fun s => φ s z.1) z.2) :=
          measurable_deriv_with_param (f := fun x t => show (Fib 1) from φ t x)
            (ht.continuous.comp continuous_swap)
        obtain ⟨_,_,_,_,_,_,_,_,_,hadj,_⟩ := hH
        let g := fun z : ℝ × (Euc 1) => inner ℂ
          (- deriv (fun s => show (Fib 1) from φ s z.2) z.1 - Hstar (φ z.1) z.2) v
        have hg : ∀ t, AEMeasurable (fun x => g (t,x)) μ := by
          intro t
          have hst : IsSmoothSec 1 1 (Euc 1) (Bundle.Trivial (Euc 1) (Fib 1)) (φ t) :=
            (sec _).mpr (contMDiff_iff_contDiff.mp (ht.comp (contMDiff_const.prodMk contMDiff_id)))
          have hstar := ((sec _).mp (hadj _ hst)).continuous
          exact (((hd.comp (measurable_id.prodMk measurable_const)).neg.sub
            hstar.measurable).inner measurable_const).aemeasurable
        convert hint g hg using 1
        apply integral_congr_ae
        filter_upwards with z
        change inner ℂ (-dtSec 1 (V := (Bundle.Trivial (Euc 1) (Fib 1))) φ z.1 z.2 - Hstar (φ z.1) z.2) (u z.2 • v) = _
        rw [inner_smul_right]
        unfold dtSec
        change u z.2 * inner ℂ (- (Trivial.trivialization (Euc 1) (Fib 1)).symmL ℂ z.2 (deriv (fun s => show (Fib 1) from φ s z.2) z.1) - Hstar (φ z.1) z.2) v = _
        rw [Trivial.symmL_trivialization]
        rfl)
    apply hno
    refine ⟨fun z => inner ℂ v (f z.1 z.2), ?_, ?_⟩
    · intro z hz
      exact (continuousAt_const.inner (reg f hf z hz).continuousAt).continuousWithinAt
    · filter_upwards [he] with z hz
      rw [hz]
      change inner ℂ v (u z.2 • v) = _
      simp [inner_smul_right,inner_self_eq_norm_sq_to_K,hv]
  have lemma4 : IsLeviCivita 1 (Euc 1)
      (fun p v Z => fderiv ℝ (show (Euc 1) → (Euc 1) from Z) p v) := by
    have sm : ∀ Z : (Euc 1) → (Euc 1), IsSmoothVF 1 (Euc 1) Z ↔ ContDiff ℝ ∞ Z := by
      intro Z
      rw [contDiff_iff_contDiffAt]
      exact forall_congr' (fun p => contMDiffAt_vectorSpace_iff_contDiffAt (V := Z))
    have dif := fun (Z : (Euc 1) → (Euc 1)) (h : IsSmoothVF 1 (Euc 1) Z) (p : (Euc 1)) =>
      ((sm Z).mp h).differentiable (by simp) p
    refine ⟨fun p v w Z => map_add _ _ _, fun p a v Z => map_smul _ _ _, ?_, ?_, ?_, ?_, ?_⟩
    · intro p v Z W hZ hW
      change fderiv ℝ (fun x => (Z x : (Euc 1)) + (W x : (Euc 1))) p v = _
      erw [fderiv_fun_add (dif Z hZ p) (dif W hW p)]
      rfl
    · intro p v f Z hf hZ
      change fderiv ℝ (fun x => f x • (Z x : (Euc 1))) p v = _
      erw [mfderiv_eq_fderiv, fderiv_fun_smul ((contMDiff_iff_contDiff.mp hf).differentiable
        (by simp) p) (dif Z hZ p)]
      exact add_comm _ _
    · intro Z W hZ hW
      exact (sm _).mpr ((((sm W).mp hW).fderiv_right (by simp)).clm_apply ((sm Z).mp hZ))
    · intro p v Z W hZ hW
      erw [mfderiv_eq_fderiv, ((dif Z hZ p).hasFDerivAt.inner ℝ (dif W hW p).hasFDerivAt).fderiv]
      exact add_comm _ _
    · intro Z W hZ hW f hf p
      have h := contMDiff_iff_contDiff.mp hf
      have hd := (h.fderiv_right (m := ∞) (by simp)).differentiable (by simp) p
      simp only [mfderiv_eq_fderiv]
      change fderiv ℝ f p (fderiv ℝ (show (Euc 1) → (Euc 1) from W) p (Z p) - fderiv ℝ (show (Euc 1) → (Euc 1) from Z) p (W p)) = fderiv ℝ (fun q => fderiv ℝ f q (W q)) p (Z p) - fderiv ℝ (fun q => fderiv ℝ f q (Z q)) p (W p)
      simp only [ fderiv_clm_apply hd (dif W hW p),
        fderiv_clm_apply hd (dif Z hZ p), ContinuousLinearMap.add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, map_sub]
      change _ = (fderiv ℝ f p (fderiv ℝ (show (Euc 1) → (Euc 1) from W) p (Z p)) + fderiv ℝ (fderiv ℝ f) p (Z p) (W p)) -
        (fderiv ℝ f p (fderiv ℝ (show (Euc 1) → (Euc 1) from Z) p (W p)) + fderiv ℝ (fderiv ℝ f) p (W p) (Z p))
      erw [(h.contDiffAt (x := p)).isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)) (Z p) (W p)]
      abel
  have lemma5 : ∃ H : ((Euc 1) → (Fib 1)) → (Euc 1) → (Fib 1), IsGeneralizedLaplacian 1 1 (Euc 1)
      (fun p v Z => fderiv ℝ (show (Euc 1) → (Euc 1) from Z) p v) (Bundle.Trivial (Euc 1) (Fib 1)) (fun _ : (Euc 1) => LinearMap.flip (innerₛₗ ℂ (E := (Fib 1)))) H H := by
    let e : (Euc 1) := EuclideanSpace.single 0 1
    let D := fun (s : (Euc 1) → (Fib 1)) (p : (Euc 1)) => fderiv ℝ s p e
    have sec : ∀ s : (Euc 1) → (Fib 1), IsSmoothSec 1 1 (Euc 1) (Bundle.Trivial (Euc 1) (Fib 1)) s ↔ ContDiff ℝ ∞ s := by
      intro s
      rw [← contMDiff_iff_contDiff]
      exact forall_congr' (fun x => contMDiffAt_section (s := (show ∀ p, (Bundle.Trivial (Euc 1) (Fib 1)) p from s)) x)
    have vf : ∀ Z : (Euc 1) → (Euc 1), IsSmoothVF 1 (Euc 1) Z → ContDiff ℝ ∞ Z := by
      intro Z h
      exact contMDiff_iff_contDiff.mp ((contMDiff_snd_tangentBundle_modelSpace (Euc 1) (𝓡 1)).comp h)
    have ds : ∀ s : (Euc 1) → (Fib 1), ContDiff ℝ ∞ s → ContDiff ℝ ∞ (D s) := by
      intro s hs
      exact (hs.fderiv_right (by simp)).clm_apply contDiff_const
    have dif := fun (s : (Euc 1) → (Fib 1)) (h : IsSmoothSec 1 1 (Euc 1) (Bundle.Trivial (Euc 1) (Fib 1)) s) (p : (Euc 1)) =>
      ((sec s).mp h).differentiable (by simp) p
    refine ⟨fun s => D (D s), fun p v s => fderiv ℝ (show (Euc 1) → (Fib 1) from s) p v,
      fun _ => 0, fun p v w s => map_add _ _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p a v s
      change fderiv ℝ (show (Euc 1) → (Fib 1) from s) p (a • (v : (Euc 1))) = (a : ℂ) • _
      exact (fderiv ℝ (show (Euc 1) → (Fib 1) from s) p).map_smul a (show (Euc 1) from v) |>.trans (Complex.coe_smul a (show (Fib 1) from fderiv ℝ (show (Euc 1) → (Fib 1) from s) p v)).symm
    · intro p v s t hs ht
      change fderiv ℝ (fun x => (s x : (Fib 1)) + (t x : (Fib 1))) p v = _
      erw [fderiv_fun_add (dif s hs p) (dif t ht p)]
      rfl
    · intro p v f s hf hs
      change fderiv ℝ (fun x => f x • (s x : (Fib 1))) p v = _
      erw [mfderiv_eq_fderiv, fderiv_fun_smul ((contMDiff_iff_contDiff.mp hf).differentiable
        (by simp) p) (dif s hs p)]
      exact add_comm _ _
    · intro Z s hZ hs
      exact (sec _).mpr ((((sec s).mp hs).fderiv_right (by simp)).clm_apply (vf Z hZ))
    · intro s hs
      exact (sec _).mpr (contDiff_const (c := (0 : (Fib 1))))
    · intro p U Z _ hp hZ horth s hs
      let W : (Euc 1) → (Euc 1) := Z 0
      let S : (Euc 1) → (Fib 1) := s
      have dW := (vf W (hZ 0)).differentiable (by simp) p
      have dS := (((sec S).mp hs).fderiv_right (m := ∞) (by simp)).differentiable (by simp) p
      have he : W p = (W p 0) • e := by
        ext i
        fin_cases i
        simp [e]
      have hn : (W p 0) * (W p 0) = 1 := by
        have h : inner ℝ (W p) (W p) = 1 := (horth p hp 0 0).trans (if_pos rfl)
        rw [he, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at h
        simpa [e] using h
      rw [Fin.sum_univ_one]
      change fderiv ℝ (fun x => fderiv ℝ S x e) p e =
        (fderiv ℝ (fun x => fderiv ℝ S x (W x)) p (W p) - fderiv ℝ S p (fderiv ℝ W p (W p))) + 0
      rw [fderiv_clm_apply dS dW, fderiv_clm_apply dS (differentiableAt_const e)]
      simp only [fderiv_const, ContinuousLinearMap.zero_apply, map_zero, add_zero,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        zero_add, add_sub_cancel_left]
      rw [show fderiv ℝ (fun _ : (Euc 1) => e) p = 0 from (hasFDerivAt_const e p (𝕜 := ℝ)).fderiv, ContinuousLinearMap.zero_apply, map_zero, zero_add]
      rw [he, map_smul, map_smul, ContinuousLinearMap.smul_apply, smul_smul, hn, one_smul]
    · intro s hs
      exact (sec _).mpr (ds _ (ds _ ((sec s).mp hs)))
    · intro s t hs ht hcs hct
      let μ : Measure (Euc 1) := Measure.hausdorffMeasure (↑(1 : ℕ) : ℝ)
      haveI : μ.IsAddHaarMeasure := by
        change IsAddHaarMeasure (G := (Euc 1)) (Measure.hausdorffMeasure (↑(1 : ℕ) : ℝ))
        rw [show (↑(1 : ℕ) : ℝ) = ↑(Module.finrank ℝ (Euc 1)) by simp [Euc]]
        infer_instance
      let B : (Fib 1) →L[ℝ] (Fib 1) →L[ℝ] ℂ := (isBoundedBilinearMap_inner (𝕜 := ℂ) (E := (Fib 1))).toContinuousLinearMap
      have integ : ∀ a b : (Euc 1) → (Fib 1), ContDiff ℝ ∞ a → ContDiff ℝ ∞ b → HasCompactSupport a →
          Integrable (fun x => B (a x) (b x)) μ := by
        intro a b ha hb hc
        apply Continuous.integrable_of_hasCompactSupport ((ha.continuous.inner hb.continuous) :
          Continuous (fun x => inner ℂ (a x) (b x)))
        exact HasCompactSupport.of_support_subset_isCompact hc (fun x hx =>
          subset_closure (show a x ≠ 0 from fun h => hx (by simp [h])))
      have ibp : ∀ a b : (Euc 1) → (Fib 1), ContDiff ℝ ∞ a → ContDiff ℝ ∞ b → HasCompactSupport a →
          (∫ x, B (a x) (D b x) ∂μ) = - ∫ x, B (D a x) (b x) ∂μ := by
        intro a b ha hb hc
        exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable (v := e) (B := B)
          (integ _ _ (ds a ha) hb (hc.fderiv_apply ℝ e)) (integ _ _ ha (ds b hb) hc)
          (integ _ _ ha hb hc) (fun x _ => ha.differentiable (by simp) x)
          (fun x _ => hb.differentiable (by simp) x)
      change (∫ x, B (t x) (D (D s) x) ∂μ) = ∫ x, B (D (D t) x) (s x) ∂μ
      have cs := (sec s).mp hs
      have ct := (sec t).mp ht
      have hc : HasCompactSupport (show (Euc 1) → (Fib 1) from t) := hct
      rw [ibp t (D s) ct (ds s cs) hc, ibp (D t) s (ds t ct) cs (hc.fderiv_apply ℝ e),neg_neg]
  obtain ⟨H,hH⟩ := lemma5
  exact lemma3 _ H H lemma4 hH
