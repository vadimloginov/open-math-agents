import OMAStatements.S_mo_297180
import Mathlib
-- ID: mo-297180
-- UTC: 2026-12-22T09:53:28Z
-- SHA: b63a122b39135106b12cd17d839b83ab4a4f1a53
-- Model: GPT-6

open Complex InnerProductSpace OMA.S_mo_297180 Topology
open scoped ComplexConjugate

theorem OMA.solution : type_of% @OMA.S_mo_297180.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro E _ _ _ f U ho hf
    refine ⟨fun z hz => (hf.analyticAt (ho.mem_nhds hz)).harmonicAt, ?_⟩
    intro z hz
    have h : dY f z = I • dX f z :=
      (differentiableAt_complex_iff_differentiableAt_real.mp
        (hf.differentiableAt (ho.mem_nhds hz))).2
    unfold IsConformalAt metric
    rw [h, norm_smul, norm_I, one_mul, inner_smul_right]
    simp only [true_and, mul_re, I_re, I_im, zero_mul, one_mul]
    rw [show (inner ℂ (dX f z) (dX f z)).im = 0 from inner_self_im (𝕜 := ℂ) _, sub_zero]
  · intro E _ _ f z
    have aux (v w : E) : metric v w ≤ (‖v‖^2 + ‖w‖^2)/2 ∧
        (metric v w = (‖v‖^2 + ‖w‖^2)/2 ↔ w = v) := by
      have e : ‖v-w‖^2 = ‖v‖^2 - 2 * metric v w + ‖w‖^2 :=
        norm_sub_sq (𝕜 := ℂ) v w
      refine ⟨by linarith [sq_nonneg ‖v-w‖], ?_⟩
      rw [eq_comm (a := w), ← sub_eq_zero (a := v), ← norm_eq_zero, ← sq_eq_zero_iff]
      constructor <;> intro h <;> linarith
    have a := aux (I • dX f z) (dY f z)
    have b := aux (-(I • dX f z)) (dY f z)
    simp only [norm_neg, norm_smul, norm_I, one_mul, metric, inner_neg_left, neg_re] at a b
    unfold kahlerForm metric energy IsComplexPoint IsAntiComplexPoint
    exact ⟨a.1, a.2, by linarith [b.1], by rw [← b.2]; constructor <;> intro h <;> linarith⟩
  · intro E _ _ f U ho hc hh
    have hd (z) (hz : z ∈ U) : DifferentiableAt ℝ f z :=
      (hh z hz).1.differentiableAt (by simp)
    have core : (∃ z₀ ∈ U, ∃ᶠ z in 𝓝[≠] z₀, IsComplexPoint f z) →
        DifferentiableOn ℂ f U := by
      rintro ⟨z₀, hz₀, hf⟩ z hz
      apply DifferentiableAt.differentiableWithinAt
      refine differentiableAt_complex_iff_differentiableAt_real.mpr ⟨hd z hz, ?_⟩
      change dY f z = I • dX f z
      let F := innerSL ℂ (dY f z - I • dX f z)
      let A := reCLM.comp (F.restrictScalars ℝ)
      let B := imCLM.comp (F.restrictScalars ℝ)
      let D (l : E →L[ℝ] ℝ) (w : ℂ) : ℂ :=
        fderiv ℝ (l ∘ f) w 1 - I * fderiv ℝ (l ∘ f) w I
      have ha (l : E →L[ℝ] ℝ) : AnalyticOnNhd ℂ (D l) U :=
        fun w hw => _root_.HarmonicAt.analyticAt_complex_partial ((hh w hw).comp_CLM l)
      let G (w : ℂ) := D A w - I * D B w
      have hg : AnalyticOnNhd ℂ G U := fun w hw =>
        (ha A w hw).sub (analyticAt_const.mul (ha B w hw))
      have he (w) (hw : w ∈ U) : G w = 0 ↔ F (dY f w - I • dX f w) = 0 := by
        unfold G D
        rw [fderiv_comp w A.differentiableAt (hd w hw),
          fderiv_comp w B.differentiableAt (hd w hw), A.fderiv, B.fderiv]
        simp [A, B, dY, dX, Complex.ext_iff]
        <;> constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith
      have hfreq : ∃ᶠ w in 𝓝[≠] z₀, G w = (fun _ => (0 : ℂ)) w := by
        apply (hf.and_eventually (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hz₀) : ∀ᶠ w in 𝓝[≠] z₀, w ∈ U)).mono
        rintro w ⟨hw, hu⟩
        apply (he w hu).mpr
        rw [show dY f w = I • dX f w from hw, sub_self, map_zero]
      have hzero := hg.eqOn_of_preconnected_of_frequently_eq
        analyticOnNhd_const hc hz₀ hfreq hz
      exact sub_eq_zero.mp (inner_self_eq_zero (𝕜 := ℂ) |>.mp ((he z hz).mp hzero))
    refine ⟨core, ?_⟩
    rintro ⟨V, hv, ⟨w, hw⟩, hs, hV⟩
    apply core
    refine ⟨w, hs hw, Filter.Eventually.frequently ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hv.mem_nhds hw)] with y hy
    exact (differentiableAt_complex_iff_differentiableAt_real.mp
      (hV.differentiableAt (hv.mem_nhds hy))).2
  · intro f U ho hc hs hf
    let r (z : ℂ) := dY f z / dX f z
    have hr (z) (hz : z ∈ U) : r z = I ∨ r z = -I := by
      obtain ⟨⟨hn, he⟩, hx⟩ := hf z hz
      have h0 : (r z).re = 0 := by
        simp [metric, RCLike.inner_apply] at he
        unfold r
        rw [Complex.div_re, ← add_div, he, zero_div]
      have h1 : ‖r z‖ = 1 := by
        unfold r
        rw [norm_div, ← hn, div_self (norm_ne_zero_iff.mpr hx)]
      have h2 := Complex.normSq_eq_norm_sq (r z)
      rw [Complex.normSq_apply, h0, h1] at h2
      have hp : ((r z).im - 1) * ((r z).im + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hp with h | h
      · exact Or.inl (Complex.ext h0 (by simp; linarith))
      · exact Or.inr (Complex.ext (by simp [h0]) (by simp; linarith))
    have ht := hs.continuousOn_fderiv_of_isOpen ho le_rfl
    have hcont : ContinuousOn r U :=
      (ht.clm_apply continuousOn_const).div (ht.clm_apply continuousOn_const)
        (fun z hz => (hf z hz).2)
    have hfin : (r '' U).Finite := by
      apply (Set.finite_singleton (-I) |>.insert I).subset
      rintro _ ⟨z, hz, rfl⟩
      exact hr z hz
    have hsub := (hc.image r hcont).isDiscrete_iff_subsingleton.mp hfin.isDiscrete
    have hd (z) (hz : z ∈ U) := (hs.differentiableOn (by simp)).differentiableAt (ho.mem_nhds hz)
    by_cases h : I ∈ r '' U
    · left
      intro z hz
      apply DifferentiableAt.differentiableWithinAt
      refine differentiableAt_complex_iff_differentiableAt_real.mpr ⟨hd z hz, ?_⟩
      exact (div_eq_iff (hf z hz).2).mp (hsub (Set.mem_image_of_mem r hz) h)
    · right
      intro z hz
      have hr' := (hr z hz).resolve_left (fun e => h ⟨z, hz, e⟩)
      have he := (div_eq_iff (hf z hz).2).mp hr'
      change DifferentiableWithinAt ℂ (conjCLE ∘ f) U z
      apply DifferentiableAt.differentiableWithinAt
      refine differentiableAt_complex_iff_differentiableAt_real.mpr
        ⟨conjCLE.differentiableAt.comp z (hd z hz), ?_⟩
      rw [fderiv_comp z conjCLE.differentiableAt (hd z hz)]
      rw [show fderiv ℝ (⇑conjCLE) (f z) = conjCLE.toContinuousLinearMap from conjCLE.toContinuousLinearMap.fderiv]
      change conj (dY f z) = I • conj (dX f z)
      simp [he]
  · let L : ℂ →ₗ[ℝ] EuclideanSpace ℂ (Fin 2) :=
      { toFun := zzbar
        map_add' := by intro x y; ext i; fin_cases i <;> simp [zzbar]
        map_smul' := by intro r x; ext i; fin_cases i <;> simp [zzbar] }
    let T := L.toContinuousLinearMap
    refine ⟨fun z _ => (analyticAt_id (𝕜 := ℂ) (z := z)).harmonicAt.comp_CLM T, ?_⟩
    intro z
    have h : fderiv ℝ zzbar z = T := T.fderiv
    unfold IsConformalAt metric IsComplexPoint IsAntiComplexPoint dX dY
    rw [h]
    change (‖zzbar 1‖ = ‖zzbar I‖ ∧ (inner ℂ (zzbar 1) (zzbar I)).re = 0) ∧
      zzbar 1 ≠ 0 ∧ zzbar I ≠ I • zzbar 1 ∧ zzbar I ≠ -(I • zzbar 1)
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · simp [EuclideanSpace.norm_eq, zzbar, Fin.sum_univ_two]
    · simp [PiLp.inner_apply, zzbar, Fin.sum_univ_two, RCLike.inner_apply]
    · intro he
      simpa [zzbar] using congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) he
    · intro he
      have h' := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => (v 1).im) he
      norm_num [zzbar] at h'
    · intro he
      have h' := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => (v 0).im) he
      norm_num [zzbar] at h'
