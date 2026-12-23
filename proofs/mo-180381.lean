import OMAStatements.S_mo_180381
import Mathlib
-- ID: mo-180381
-- UTC: 2026-12-23T00:30:00Z
-- SHA: a908c19c9be489fa5d6641419fcda4f569f3f5ca
-- Model: GPT-6

open Filter Topology OMA.S_mo_180381

open scoped Classical
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_180381.main := by
  have part1 (L : PeriodPair) (c : ℂ) :
      ∃ a : ℂ, a ∉ L.lattice ∧ L.weierstrassP a = c := by
    classical
    by_contra! h
    let f := fun z : ℂ => if z ∈ L.lattice then 0 else (L.weierstrassP z - c)⁻¹
    have hd : Differentiable ℂ f := by
      intro x
      by_cases hx : x ∈ L.lattice
      · have he := (L.analyticAt_weierstrassPExcept x).differentiableAt
        have hh : DifferentiableAt ℂ (fun z : ℂ => (z-x)^2 /
            ((z-x)^2 * L.weierstrassPExcept x z + 1 - (z-x)^2 / x^2 - (z-x)^2*c)) x := by
          apply DifferentiableAt.div
          · fun_prop
          · fun_prop
          · simp
        apply hh.congr_of_eventuallyEq
        filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds x] with z hz
        by_cases e : z = x
        · simp [f,e,hx]
        have hn : z ∉ L.lattice := fun h' => hz ⟨h',e⟩
        have H := L.ite_eq_one_sub_sq_mul_weierstrassP x hx z
        rw [if_neg e] at H
        simp only [f, if_neg hn, ← H, ← mul_sub]
        field_simp [sub_ne_zero.mpr e]
      · have hd := (L.analyticOnNhd_weierstrassP x hx).differentiableAt
        apply ((hd.sub_const c).inv (sub_ne_zero.mpr (h x hx))).congr_of_eventuallyEq
        filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hx] with z hz
        exact if_neg hz
    have hb := IsZLattice.isCompact_range_of_periodic L.lattice f hd.continuous (by
      intro z w hw
      have hi : z + w ∈ L.lattice ↔ z ∈ L.lattice := by
        exact add_mem_cancel_right hw
      simp only [f, hi, L.weierstrassP_add_coe z ⟨w,hw⟩])
    have hn := L.ω₁_div_two_notMem_lattice
    have eq := hd.apply_eq_apply_of_bounded hb.isBounded (L.ω₁ / 2) 0
    simp [f,hn,sub_ne_zero.mpr (h _ hn)] at eq

  have part2 (L : PeriodPair) (x : ℂ) (hx : x ∉ L.lattice) :
      HasDerivAt (weierstrassZeta L) (- L.weierstrassP x) x := by
    classical
    let A (l : L.lattice) (z : ℂ) := 1 / (z - (l : ℂ)) + 1 / (l : ℂ) + z / (l : ℂ)^2
    have ht := hasSumLocallyUniformly_iff_tendstoLocallyUniformly.mp
      L.hasSumLocallyUniformly_weierstrassP
    refine hasDerivAt_of_tendstoLocallyUniformlyOn
      (f := fun s : Finset L.lattice => fun z => ∑ l ∈ s, A l z)
      L.isClosed_lattice.isOpen_compl ht.neg.tendstoLocallyUniformlyOn ?_ ?_ hx
    · apply Eventually.of_forall
      intro s y hy
      simp only [Pi.neg_apply, ← Finset.sum_neg_distrib]
      apply HasDerivAt.fun_sum
      intro l _
      have hn : y - (l : ℂ) ≠ 0 := sub_ne_zero.mpr (fun e => hy (e.symm ▸ l.property))
      unfold A
      convert! ((((hasDerivAt_const y (1 : ℂ)).div
        ((hasDerivAt_id' y).sub_const (l : ℂ)) hn).add_const (1 / (l : ℂ))).add
        ((hasDerivAt_id' y).div_const ((l : ℂ)^2))) using 1
      ring
    intro y hy
    let B (l : L.lattice) := y^2 / (y - (l : ℂ)) / (l : ℂ)^2
    have hs : Summable B := by
      refine Summable.of_norm_bounded ((((L.hasSum_sumInvPow y (r:=3) (by decide)).summable.norm).add
        (L.hasSum_sumInvPow 0 (r:=3) (by decide)).summable.norm).mul_left (‖y‖^2)) ?_
      intro l
      simp only [B, norm_mul, norm_pow, norm_inv, sub_zero, norm_sub_rev (l : ℂ) y,
        div_eq_mul_inv, ← inv_pow]
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases le_total ‖y - (l : ℂ)‖⁻¹ ‖(l : ℂ)‖⁻¹ with h|h
      · refine le_add_of_nonneg_of_le (by positivity) ?_
        simp only [pow_succ', pow_zero, mul_one]
        gcongr
      · refine le_add_of_le_of_nonneg ?_ (by positivity)
        simp only [pow_succ', pow_zero, mul_one]
        gcongr
    have hb : HasSum B (∑' l : NonzeroPeriod L, A l.val y) := by
      rw [← hasSum_subtype_iff_of_support_subset (s := {l : L.lattice | (l : ℂ) ≠ 0})
        (by intro l hl; exact fun e => hl (by simp [B,e]))]
      have he : B ∘ (Subtype.val : NonzeroPeriod L → L.lattice) = fun l => A l.val y := by
        funext l
        have h := l.property
        have hn : y - (l.val : ℂ) ≠ 0 := sub_ne_zero.mpr (fun e => hy (e.symm ▸ l.val.property))
        simp only [Function.comp_apply, B, A]
        field_simp
        ring
      have H := (hs.subtype (fun l => (l : ℂ) ≠ 0)).hasSum
      rw [← he]
      exact H
    change HasSum (fun l => A l y) (1/y + ∑' l : NonzeroPeriod L, A l.val y)
    convert! (hasSum_ite_eq (0 : L.lattice) (1/y)).add hb using 1
    funext l
    by_cases e : l = 0
    · simp [A,B,e]
    have h : (l : ℂ) ≠ 0 := fun he => e (Subtype.ext he)
    have hn : y - (l : ℂ) ≠ 0 := sub_ne_zero.mpr (fun e => hy (e.symm ▸ l.property))
    simp [A,B,e]
    field_simp
    ring

  have part3 (L : PeriodPair) (a : ℂ) (t : ℝ)
      (ha : a ∉ L.lattice) (hm : (t : ℂ) - a ∉ L.lattice) (hp : (t : ℂ) + a ∉ L.lattice)
      (hD : L.derivWeierstrassP a = 0)
      (hne : deriv L.derivWeierstrassP a ≠ 0)
      (hc : L.weierstrassP t ≠ L.weierstrassP a)
      (law : ∀ᶠ u in 𝓝 a, (weierstrassZeta L (t - u) - weierstrassZeta L (t + u) +
          2 * weierstrassZeta L u) * (L.weierstrassP t - L.weierstrassP u) =
            L.derivWeierstrassP u) :
      HasDerivAt (fun r : ℝ => branchPrimitive L a r)
        (1 / (L.weierstrassP t - L.weierstrassP a)) t := by
    have H := (L.analyticOnNhd_weierstrassP a ha).differentiableAt.hasDerivAt
    rw [L.deriv_weierstrassP, hD] at H
    have m := part2 L _ hm
    have p := part2 L _ hp
    have i := hasDerivAt_id' a
    have E := ((((m.comp a (i.const_sub (t : ℂ))).sub (p.comp a (i.const_add (t : ℂ)))).add
      ((part2 L a ha).const_mul 2)).mul (H.const_sub (L.weierstrassP t)))
    have d := (E.congr_of_eventuallyEq (f₁ := L.derivWeierstrassP) (law.mono fun _ h => h.symm)).deriv
    simp only [mul_zero, add_zero, mul_one, neg_zero] at d
    have j := hasDerivAt_id' (t : ℂ)
    have D := ((((m.comp (t : ℂ) (j.sub_const a)).neg.sub (p.comp (t : ℂ) (j.add_const a))).sub
      (j.const_mul (2 * L.weierstrassP a))).div_const (deriv L.derivWeierstrassP a))
    convert! D.comp_ofReal using 1
    apply (div_eq_div_iff (sub_ne_zero.mpr hc) hne).mpr
    rw [d]
    ring

  have part4 (L : PeriodPair) (a : ℂ) (ha : a ∉ L.lattice)
      (h : L.derivWeierstrassP a = 0) : deriv L.derivWeierstrassP a ≠ 0 := by
    let P := L.weierstrassP
    let F := fun z => P z - P a
    let G := fun z => 4 * (P z ^ 2 + P z * P a + P a ^ 2) - L.g₂
    have hp : AnalyticAt ℂ P a := L.analyticOnNhd_weierstrassP a ha
    have hf : AnalyticAt ℂ F a := hp.sub analyticAt_const
    have hg : AnalyticAt ℂ G a := by unfold G; fun_prop
    have hd := L.analyticOnNhd_derivWeierstrassP a ha
    have he : L.derivWeierstrassP ^ 2 =ᶠ[𝓝 a] F * G := by
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds ha] with z hz
      simp only [Pi.pow_apply, Pi.mul_apply, F, G, P]
      rw [L.derivWeierstrassP_sq z hz]
      have H := L.derivWeierstrassP_sq a ha
      rw [h] at H
      linear_combination -H
    have ho := hp.analyticOrderAt_deriv_add_one
    change analyticOrderAt (deriv L.weierstrassP) a + 1 = analyticOrderAt F a at ho
    rw [L.deriv_weierstrassP] at ho
    have hn : analyticOrderAt F a ≠ ⊤ := by
      intro ht
      have hc : (L.lattice : Set ℂ).Countable := by
        exact (countable_of_Lindelof_of_discrete (X := L.lattice))
      have heq : P =ᶠ[𝓝 a] fun _ => P a :=
        (analyticOrderAt_eq_top.mp ht).mono fun _ e => sub_eq_zero.mp e
      have H := L.analyticOnNhd_weierstrassP.eqOn_of_preconnected_of_eventuallyEq
        analyticOnNhd_const (hc.isPathConnected_compl_of_one_lt_rank
          (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected ha heq
      obtain ⟨z,hz,hz'⟩ := part1 L (P a + 1)
      have hz'' : L.weierstrassP z = P a := H hz
      rw [hz''] at hz'
      simpa using hz'.symm
    obtain ⟨n,hn'⟩ := ENat.ne_top_iff_exists.mp (show analyticOrderAt L.derivWeierstrassP a ≠ ⊤ by
      intro ht; rw [← ho,ht,top_add] at hn; contradiction)
    have heq := analyticOrderAt_congr he
    rw [analyticOrderAt_pow hd, analyticOrderAt_mul hf hg, ← ho, ← hn', two_smul] at heq
    by_cases e : G a = 0
    · let Q := fun z => 4 * (P z + 2 * P a)
      have hq : AnalyticAt ℂ Q a := by unfold Q; fun_prop
      have eg : G = F * Q := by
        funext z
        simp only [Pi.mul_apply, G, F, Q]
        unfold G at e
        linear_combination e
      rw [eg, analyticOrderAt_mul hf hq, ← ho, ← hn'] at heq
      have hl : (n : ℕ∞) + 1 + (n + 1) ≤ n + n := by
        conv_rhs => rw [heq]
        exact add_le_add le_rfl (le_add_right le_rfl)
      have hl' : n + 1 + (n + 1) ≤ n + n := by exact_mod_cast hl
      omega
    rw [analyticOrderAt_eq_zero.mpr (.inr e), add_zero] at heq
    have hn1 : n = 1 := by exact Nat.add_left_cancel (by exact_mod_cast heq : n+n = n+1)
    have hd' := hd.analyticOrderAt_deriv_add_one
    simp only [h, sub_zero, ← hn', hn1, Nat.cast_one] at hd'
    have hz : analyticOrderAt (deriv L.derivWeierstrassP) a = 0 := by
      exact WithTop.add_right_cancel (show (1 : ℕ∞) ≠ ⊤ by simp) (hd'.trans (zero_add 1).symm)
    exact (analyticOrderAt_eq_zero.mp hz).resolve_left (not_not.mpr hd.deriv)

  have part5 (L : PeriodPair) (a : ℂ) (t : ℝ)
      (hD : L.derivWeierstrassP a ≠ 0)
      (hc : L.weierstrassP t ≠ L.weierstrassP a)
      (hm : weierstrassSigma L (t-a) ≠ 0) (hp : weierstrassSigma L (t+a) ≠ 0)
      (m : HasDerivAt (weierstrassSigma L)
        (weierstrassZeta L (t-a) * weierstrassSigma L (t-a)) (t-a))
      (p : HasDerivAt (weierstrassSigma L)
        (weierstrassZeta L (t+a) * weierstrassSigma L (t+a)) (t+a))
      (law : (weierstrassZeta L (t - a) - weierstrassZeta L (t + a) +
          2 * weierstrassZeta L a) * (L.weierstrassP t - L.weierstrassP a) =
            L.derivWeierstrassP a) :
      HasDerivAt (fun r : ℝ => regularPrimitive L a t r)
        (1 / (L.weierstrassP t - L.weierstrassP a)) t := by
    have j := hasDerivAt_id' (t : ℂ)
    have D := ((m.comp (t : ℂ) (j.sub_const a)).mul_const (weierstrassSigma L (t+a))).div
      ((p.comp (t : ℂ) (j.add_const a)).mul_const (weierstrassSigma L (t-a))) (mul_ne_zero hp hm)
    have E := D.clog (by
      simp only [Pi.div_apply, Function.comp_apply]
      rw [mul_comm (weierstrassSigma L (t-a)),div_self (mul_ne_zero hp hm)]
      exact Complex.one_mem_slitPlane)
    have H := (E.add ((j.sub_const (t : ℂ)).const_mul (2 * weierstrassZeta L a))).div_const
      (L.derivWeierstrassP a)
    convert! H.comp_ofReal using 1
    apply (div_eq_div_iff (sub_ne_zero.mpr hc) hD).mpr
    rw [one_mul, ← law]
    simp only [Pi.div_apply, Function.comp_apply]
    field_simp

  have part6 (L : PeriodPair) (x : ℂ) (hx : x ∉ L.lattice) :
      weierstrassSigma L x ≠ 0 ∧ HasDerivAt (weierstrassSigma L)
        (weierstrassZeta L x * weierstrassSigma L x) x := by
    classical
    have bound (z : ℂ) (hz : ‖z‖ ≤ 1/2) :
        ‖(1-z) * Complex.exp (z + z^2/2) - 1‖ ≤ 2 * ‖z‖^3 := by
      have H := Complex.norm_log_sub_logTaylor_le 2 (z := -z) (by rw [norm_neg]; linarith)
      have E : Complex.logTaylor (2+1) (-z) = -(z+z^2/2) := by
        norm_num [Complex.logTaylor, Finset.sum_range_succ]
        ring
      rw [E, sub_neg_eq_add, norm_neg, ← sub_eq_add_neg] at H
      have I : (1 - ‖z‖)⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
      have B : ‖Complex.log (1-z) + (z + z^2/2)‖ ≤ ‖z‖^3 := by
        refine H.trans ?_
        norm_num
        rw [div_le_iff₀ (by norm_num)]
        exact mul_le_mul_of_nonneg_left (I.trans (by norm_num)) (by positivity)
      have N : 1-z ≠ 0 := sub_ne_zero.mpr (by rintro rfl; norm_num at hz)
      have C := Complex.norm_exp_sub_one_le (B.trans (pow_le_one₀ (norm_nonneg _) (by linarith)))
      rw [Complex.exp_add, Complex.exp_log N] at C
      exact C.trans (by gcongr)
    let f (l : NonzeroPeriod L) (y : ℂ) := (1-y/(l.val : ℂ)) *
      Complex.exp (y/(l.val : ℂ) + (y/(l.val : ℂ))^2/2)
    let r := ‖x‖+1
    let U := Metric.ball (0 : ℂ) r
    have hu : x ∈ U := by simp [U,r]
    let u := fun l : NonzeroPeriod L => r^3 * ‖(l.val : ℂ)‖⁻¹ ^ 3
    have hs : Summable u := by
      simpa [u, ← inv_pow, Function.comp_def] using
        (((L.hasSum_sumInvPow 0 (r:=3) (by decide)).summable.norm).subtype
          (fun l => (l : ℂ) ≠ 0)).mul_left (r^3)
    have he : ∀ᶠ l in cofinite, ∀ y ∈ U, ‖f l y - 1‖ ≤ 2 * u l := by
      filter_upwards [hs.tendsto_cofinite_zero.eventually (gt_mem_nhds (show (0:ℝ) < (1/2)^3 by norm_num))]
        with l hl y hy
      have h : ‖y / (l.val : ℂ)‖^3 ≤ u l := by
        rw [norm_div, div_eq_mul_inv, mul_pow]
        have h' : ‖y‖ < r := by simpa [U] using hy
        unfold u
        gcongr
      have h' : ‖y / (l.val : ℂ)‖ ≤ 1/2 := by
        by_contra! h'
        exact (not_le_of_gt (h.trans_lt hl)) (by gcongr)
      exact (bound _ h').trans (by gcongr)
    have hd (l : NonzeroPeriod L) : Differentiable ℂ (f l) := by unfold f; fun_prop
    have hm : MultipliableLocallyUniformlyOn f U := by
      simpa using (hs.mul_left 2).multipliableLocallyUniformlyOn_one_add
        (f := fun l y => f l y - 1) Metric.isOpen_ball he (fun l => ((hd l).continuous.sub continuous_const).continuousOn)
    have hn (l : NonzeroPeriod L) : 1 - x / (l.val : ℂ) ≠ 0 := by
      apply sub_ne_zero.mpr
      intro e
      exact hx (((div_eq_one_iff_eq l.property).mp e.symm).symm ▸ l.val.property)
    have hn' (l : NonzeroPeriod L) : f l x ≠ 0 := mul_ne_zero (hn l) (Complex.exp_ne_zero _)
    have hnz : ∏' l, f l x ≠ 0 := by
      have H : Summable (fun l => f l x - 1) := Summable.of_norm_bounded_eventually
        (hs.mul_left 2) (he.mono fun _ h => h x hu)
      simpa using tprod_one_add_ne_zero_of_summable (f := fun l => f l x - 1)
        (by simpa using hn') H.norm
    have hd' : DifferentiableAt ℂ (fun y => ∏' l, f l y) x := by
      apply DifferentiableOn.differentiableAt _ (Metric.isOpen_ball.mem_nhds hu)
      exact hm.hasProdLocallyUniformlyOn.differentiableOn
        (.of_forall fun s => by simpa [Finset.prod_fn] using
          DifferentiableOn.finsetProd (u := s) (fun l _ => (hd l).differentiableOn (s := U))) Metric.isOpen_ball
    have hl (l : NonzeroPeriod L) : logDeriv (f l) x =
        1 / (x - (l.val : ℂ)) + 1 / (l.val : ℂ) + x / (l.val : ℂ)^2 := by
      have i := (hasDerivAt_id' x).div_const (l.val : ℂ)
      have D := (i.const_sub 1).mul (i.add ((i.pow 2).div_const 2)).cexp
      have h := l.property
      have hn0 := hn l
      have he0 : x - (l.val : ℂ) ≠ 0 := sub_ne_zero.mpr (fun e => hx (e.symm ▸ l.val.property))
      rw [logDeriv_apply, div_eq_iff (hn' l)]
      refine D.deriv.trans ?_
      simp only [f, Pi.pow_apply, Pi.add_apply]
      push_cast
      field_simp
      ring
    have hsum : Summable fun l => logDeriv (f l) x := by
      simp_rw [hl]
      let B (l : L.lattice) := x^2 / (x - (l : ℂ)) / (l : ℂ)^2
      have hs : Summable B := by
        refine Summable.of_norm_bounded ((((L.hasSum_sumInvPow x (r:=3) (by decide)).summable.norm).add
          (L.hasSum_sumInvPow 0 (r:=3) (by decide)).summable.norm).mul_left (‖x‖^2)) ?_
        intro l
        simp only [B, norm_mul, norm_pow, norm_inv, sub_zero, norm_sub_rev (l : ℂ) x,
          div_eq_mul_inv, ← inv_pow]
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rcases le_total ‖x - (l : ℂ)‖⁻¹ ‖(l : ℂ)‖⁻¹ with h|h
        · refine le_add_of_nonneg_of_le (by positivity) ?_
          simp only [pow_succ', pow_zero, mul_one]
          gcongr
        · refine le_add_of_le_of_nonneg ?_ (by positivity)
          simp only [pow_succ', pow_zero, mul_one]
          gcongr
    
      convert! hs.subtype (fun l => (l : ℂ) ≠ 0) using 1
      funext l
      have h := l.property
      have he0 : x - (l.val : ℂ) ≠ 0 := sub_ne_zero.mpr (fun e => hx (e.symm ▸ l.val.property))
      simp only [B, Function.comp_apply]
      field_simp
      ring
    have h0 : x ≠ 0 := by rintro rfl; exact hx (zero_mem _)
    have ns : weierstrassSigma L x ≠ 0 := mul_ne_zero h0 hnz
    refine ⟨ns, ?_⟩
    have H := logDeriv_mul x (f := id) h0 hnz differentiableAt_id hd'
    rw [logDeriv_id, logDeriv_tprod_eq_tsum Metric.isOpen_ball hu hn'
      (fun l => (hd l).differentiableOn) hsum hm hnz] at H
    simp_rw [hl] at H
    have E : deriv (weierstrassSigma L) x / weierstrassSigma L x = weierstrassZeta L x := H
    rw [← (div_eq_iff ns).mp E]
    exact (differentiableAt_id.mul hd').hasDerivAt

  have part7
      (law : ∀ (L : PeriodPair) (t a : ℂ), t ∉ L.lattice → a ∉ L.lattice →
        t-a ∉ L.lattice → t+a ∉ L.lattice →
        (weierstrassZeta L (t-a) - weierstrassZeta L (t+a) + 2 * weierstrassZeta L a) *
          (L.weierstrassP t - L.weierstrassP a) = L.derivWeierstrassP a) :
      type_of% @OMA.S_mo_180381.main := by
    intro L _ _ c t ht hc
    obtain ⟨a,ha,he⟩ := part1 L c
    refine ⟨a,ha,he,?_⟩
    rw [← he] at hc ⊢
    have hm : (t : ℂ)-a ∉ L.lattice := by
      intro h
      apply hc
      simpa using L.weierstrassP_add_coe a ⟨_,h⟩
    have hp : (t : ℂ)+a ∉ L.lattice := by
      intro h
      apply hc
      simpa [add_comm, add_left_comm, add_assoc] using L.weierstrassP_add_coe (-a) ⟨_,h⟩
    by_cases h : L.derivWeierstrassP a = 0
    · have hn := part4 L a ha h
      refine Or.inr ⟨h,hn,part3 L a t ha hm hp h hn hc ?_⟩
      have hu := L.isClosed_lattice.isOpen_compl
      filter_upwards [hu.mem_nhds ha,
        (continuousAt_const.sub continuousAt_id).preimage_mem_nhds (hu.mem_nhds hm),
        (continuousAt_const.add continuousAt_id).preimage_mem_nhds (hu.mem_nhds hp)]
        with u h₁ h₂ h₃
      exact law L t u ht h₁ h₂ h₃
    · obtain ⟨m,dm⟩ := part6 L _ hm
      obtain ⟨p,dp⟩ := part6 L _ hp
      exact Or.inl ⟨h, part5 L a t h hc m p dm dp (law L t a ht ha hm hp)⟩

  have part8 (L : PeriodPair) (w : L.lattice) :
      ∃ c : ℂ, ∀ z : ℂ, z ∉ L.lattice → weierstrassZeta L (z+w) = weierstrassZeta L z + c := by
    let a := L.ω₁ / 2
    refine ⟨weierstrassZeta L (a+w) - weierstrassZeta L a, ?_⟩
    have H (z : ℂ) (hz : z ∉ L.lattice) :
        HasDerivAt (fun y : ℂ => weierstrassZeta L (y+w)) (-L.weierstrassP z) z := by
      have h : z + w ∉ L.lattice := fun e => hz (by simpa using sub_mem e w.property)
      simpa [Function.comp_def] using (part2 L _ h).comp z ((hasDerivAt_id' z).add_const (w : ℂ))
    apply L.isClosed_lattice.isOpen_compl.eqOn_of_deriv_eq (𝕜 := ℂ)
      (x := a) (f := fun z => weierstrassZeta L (z+w))
      (g := fun z => weierstrassZeta L z + (weierstrassZeta L (a+w) - weierstrassZeta L a))
    · exact (Set.Countable.isConnected_compl_of_one_lt_rank (by simp)
        (countable_of_Lindelof_of_discrete (X := L.lattice))).2
    · exact fun z hz => (H z hz).differentiableAt.differentiableWithinAt
    · exact fun z hz => ((part2 L z hz).add_const _).differentiableAt.differentiableWithinAt
    · exact fun z hz => (H z hz).deriv.trans ((part2 L z hz).add_const _).deriv.symm
    · exact L.ω₁_div_two_notMem_lattice
    · ring

  have part9 (L : PeriodPair) (z : ℂ) :
      weierstrassZeta L (-z) = -weierstrassZeta L z := by
    let e : NonzeroPeriod L ≃ NonzeroPeriod L :=
      ⟨fun l => ⟨-l.val, by simpa using l.property⟩,
       fun l => ⟨-l.val, by simpa using l.property⟩,
       fun l => Subtype.ext (neg_neg _), fun l => Subtype.ext (neg_neg _)⟩
    unfold weierstrassZeta
    rw [← e.tsum_eq, neg_add, ← tsum_neg]
    congr 1
    · simp
    · apply tsum_congr
      intro l
      change 1 / (-z - -(l.val : ℂ)) + 1 / -(l.val : ℂ) + -z / (-(l.val : ℂ))^2 = _
      rw [show -z - -(l.val : ℂ) = -(z - (l.val : ℂ)) by ring]
      simp only [div_neg, neg_div, neg_sq]; ring

  have part10 (L : PeriodPair) (x : ℂ) (hx : x ∈ ((L.lattice : Set ℂ) \ {0})ᶜ) :
      HasDerivAt (fun z => weierstrassZeta L z - 1/z) (- L.weierstrassPExcept 0 x) x := by
    classical
    let A (l : L.lattice) (z : ℂ) := 1 / (z - (l : ℂ)) + 1 / (l : ℂ) + z / (l : ℂ)^2
    have ht := hasSumLocallyUniformly_iff_tendstoLocallyUniformly.mp
      (L.hasSumLocallyUniformly_weierstrassPExcept 0)
    refine hasDerivAt_of_tendstoLocallyUniformlyOn
      (f := fun s : Finset L.lattice => fun z => ∑ l ∈ s, if (l : ℂ) = 0 then 0 else A l z)
      L.isOpen_compl_lattice_sdiff ht.neg.tendstoLocallyUniformlyOn ?_ ?_ hx
    · apply Eventually.of_forall
      intro s y hy
      simp only [Pi.neg_apply, ← Finset.sum_neg_distrib]
      apply HasDerivAt.fun_sum (A := fun (l : L.lattice) z => if (l : ℂ) = 0 then 0 else A l z)
      intro l _
      by_cases h : (l : ℂ) = 0
      · simp [h]; exact hasDerivAt_const _ _
      simp only [if_neg h]
      have hn : y - (l : ℂ) ≠ 0 := sub_ne_zero.mpr (fun e => hy ⟨e.symm ▸ l.property, e.symm ▸ h⟩)
      unfold A
      convert! ((((hasDerivAt_const y (1 : ℂ)).div
        ((hasDerivAt_id' y).sub_const (l : ℂ)) hn).add_const (1 / (l : ℂ))).add
        ((hasDerivAt_id' y).div_const ((l : ℂ)^2))) using 1
      ring
    intro y hy
    let B (l : L.lattice) := y^2 / (y - (l : ℂ)) / (l : ℂ)^2
    have hs : Summable B := by
      refine Summable.of_norm_bounded ((((L.hasSum_sumInvPow y (r:=3) (by decide)).summable.norm).add
        (L.hasSum_sumInvPow 0 (r:=3) (by decide)).summable.norm).mul_left (‖y‖^2)) ?_
      intro l
      simp only [B, norm_mul, norm_pow, norm_inv, sub_zero, norm_sub_rev (l : ℂ) y,
        div_eq_mul_inv, ← inv_pow]
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases le_total ‖y - (l : ℂ)‖⁻¹ ‖(l : ℂ)‖⁻¹ with h|h
      · refine le_add_of_nonneg_of_le (by positivity) ?_
        simp only [pow_succ', pow_zero, mul_one]
        gcongr
      · refine le_add_of_le_of_nonneg ?_ (by positivity)
        simp only [pow_succ', pow_zero, mul_one]
        gcongr
    have hb : HasSum B (∑' l : NonzeroPeriod L, A l.val y) := by
      rw [← hasSum_subtype_iff_of_support_subset (s := {l : L.lattice | (l : ℂ) ≠ 0})
        (by intro l hl; exact fun e => hl (by simp [B,e]))]
      have he : B ∘ (Subtype.val : NonzeroPeriod L → L.lattice) = fun l => A l.val y := by
        funext l
        have h := l.property
        have hn : y - (l.val : ℂ) ≠ 0 := sub_ne_zero.mpr (fun e => hy ⟨e.symm ▸ l.val.property, e.symm ▸ h⟩)
        simp only [Function.comp_apply, B, A]
        field_simp
        ring
      have H := (hs.subtype (fun l => (l : ℂ) ≠ 0)).hasSum
      rw [← he]
      exact H
    change HasSum (fun l : L.lattice => if (l : ℂ) = 0 then 0 else A l y)
      (1/y + (∑' l : NonzeroPeriod L, A l.val y) - 1/y)
    rw [add_sub_cancel_left]
    convert! hb using 1
    funext l
    by_cases e : l = 0
    · simp [A,B,e]
    have h : (l : ℂ) ≠ 0 := fun he => e (Subtype.ext he)
    have hn : y - (l : ℂ) ≠ 0 := sub_ne_zero.mpr (fun e => hy ⟨e.symm ▸ l.property, e.symm ▸ h⟩)
    simp [A,B,e]
    field_simp
    ring



  have part11 (L : PeriodPair) (a t : ℂ) (ha : a ∉ L.lattice) (ht : t ∉ L.lattice) :
      DifferentiableAt ℂ (fun z => weierstrassZeta L (z-a) * (L.weierstrassP z - L.weierstrassP a) +
        (if z-a ∈ L.lattice then L.derivWeierstrassP a else 0)) t := by
    classical
    have H := L.analyticOnNhd_weierstrassP t ht
    by_cases e : t-a ∈ L.lattice
    · obtain ⟨c,hc⟩ := part8 L ⟨_,e⟩
      have d := ((Complex.differentiableOn_dslope (L.isClosed_lattice.isOpen_compl.mem_nhds ht)).mpr
        L.differentiableOn_weierstrassP).differentiableAt (L.isClosed_lattice.isOpen_compl.mem_nhds ht)
      have h0 := part10 L (t-t) (by simp)
      have he := ((h0.differentiableAt.comp (f := fun y => y-t) t (differentiableAt_id.sub_const t)).add_const c).mul
        (H.differentiableAt.sub_const (L.weierstrassP a))
      have p : L.weierstrassP t = L.weierstrassP a := by simpa using L.weierstrassP_add_coe a ⟨_,e⟩
      apply (he.add d).congr_of_eventuallyEq
      filter_upwards [(continuousAt_id.sub continuousAt_const).preimage_mem_nhds
        (L.compl_lattice_sdiff_singleton_mem_nhds (t-a))] with z hz
      simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply]
      by_cases h : z = t
      · have pd : L.derivWeierstrassP t = L.derivWeierstrassP a := by
          simpa using L.derivWeierstrassP_add_coe a ⟨_,e⟩
        simp [h,e,p,dslope_same,pd]
      have hn : z-a ∉ L.lattice := fun h' => hz ⟨h', fun he => h (sub_left_inj.mp (show z-a = t-a from he))⟩
      have hn' : z-t ∉ L.lattice := fun h' => hn (by simpa using add_mem h' e)
      have hZ : weierstrassZeta L (z-a) = weierstrassZeta L (z-t) + c := by
        simpa using hc _ hn'
      rw [if_neg hn,hZ]
      have hS := sub_smul_dslope L.weierstrassP t z
      rw [smul_eq_mul,p] at hS
      field_simp [sub_ne_zero.mpr h]
      linear_combination -hS
    · have D := ((part2 L _ e).differentiableAt.comp t (differentiableAt_id.sub_const a)).mul
        (H.differentiableAt.sub_const (L.weierstrassP a))
      apply D.congr_of_eventuallyEq
      filter_upwards [(continuousAt_id.sub (continuousAt_const (y := a))).preimage_mem_nhds
        (L.isClosed_lattice.isOpen_compl.mem_nhds e)] with z hz
      simp only [if_neg (show z-a ∉ L.lattice from hz),add_zero]
      rfl

  have part12 (L : PeriodPair) (t a : ℂ) (ht : t ∉ L.lattice) (ha : a ∉ L.lattice)
      (hm : t-a ∉ L.lattice) (hp : t+a ∉ L.lattice) :
      (weierstrassZeta L (t-a) - weierstrassZeta L (t+a) + 2 * weierstrassZeta L a) *
          (L.weierstrassP t - L.weierstrassP a) = L.derivWeierstrassP a := by
    let Z := weierstrassZeta L
    let P := L.weierstrassP
    let D := L.derivWeierstrassP a
    let B := fun z : ℂ => Z (z-a) - Z (z+a) + 2 * Z a
    have hn : -a ∉ L.lattice := by simpa using ha
    have hz : AnalyticOnNhd ℂ Z (L.lattice : Set ℂ)ᶜ :=
      DifferentiableOn.analyticOnNhd (fun x hx =>
        (part2 L x hx).differentiableAt.differentiableWithinAt) L.isClosed_lattice.isOpen_compl
    have hB : AnalyticAt ℂ B 0 :=
      (((hz (0-a) (by simpa using ha)).comp (f := fun y => y-a) (analyticAt_id.sub analyticAt_const)).sub
       ((hz (0+a) (by simpa using ha)).comp (f := fun y => y+a) (analyticAt_id.add analyticAt_const))).add analyticAt_const
    have h0 : B 0 = 0 := by simp [B,Z,part9]; ring
    have hd0 : deriv B 0 = 0 := by
      have i := hasDerivAt_id' (0:ℂ)
      have H := ((((part2 L (0-a) (by simpa using ha)).comp (0:ℂ) (i.sub_const a)).sub
        ((part2 L (0+a) (by simpa using ha)).comp (0:ℂ) (i.add_const a))).add_const (2*Z a)).deriv
      exact H.trans (by simp [L.weierstrassP_neg])
    obtain ⟨G,hG,eG⟩ := hB.exists_eventuallyEq_sum_add_pow_mul 2
    let F := fun z : ℂ => if z ∈ L.lattice then G 0 else
      B z * (P z - P a) + (if z-a ∈ L.lattice then D else 0) +
        (if z+a ∈ L.lattice then D else 0)
    have per (z w : ℂ) (hw : w ∈ L.lattice) : F (z+w) = F z := by
      have e (x : ℂ) : x+w ∈ L.lattice ↔ x ∈ L.lattice := add_mem_cancel_right hw
      simp only [F,P,show z+w-a=z-a+w by ring, show z+w+a=z+a+w by ring,e,
        L.weierstrassP_add_coe z ⟨w,hw⟩]
      by_cases h : z-a ∈ L.lattice
      · have eq : P z = P a := by simpa using L.weierstrassP_add_coe a ⟨_,h⟩
        simp [P] at eq
        simp [eq]
      by_cases k : z+a ∈ L.lattice
      · have eq : L.weierstrassP z = L.weierstrassP a := by
          simpa [add_comm, add_left_comm, add_assoc] using L.weierstrassP_add_coe (-a) ⟨_,k⟩
        simp [eq]
      obtain ⟨c,hc⟩ := part8 L ⟨_,hw⟩
      have E : B (z+w) = B z := by
        unfold B Z
        rw [show z+w-a=z-a+w by ring, show z+w+a=z+a+w by ring,hc _ h,hc _ k]
        ring
      rw [E]
    have d0 : DifferentiableAt ℂ F 0 := by
      have H := hG.differentiableAt.mul (((((differentiableAt_id (𝕜 := ℂ) (x := (0:ℂ))).pow 2).mul
        (L.analyticAt_weierstrassPExcept 0).differentiableAt).add_const 1).sub
        (((differentiableAt_id (𝕜 := ℂ) (x := (0:ℂ))).pow 2).mul_const (P a)))
      apply H.congr_of_eventuallyEq
      have hu := L.isClosed_lattice.isOpen_compl
      filter_upwards [eG,L.compl_lattice_sdiff_singleton_mem_nhds 0,
        (continuousAt_id.sub continuousAt_const).preimage_mem_nhds (hu.mem_nhds (show (0:ℂ)-a ∉ L.lattice by simpa using ha)),
        (continuousAt_id.add continuousAt_const).preimage_mem_nhds (hu.mem_nhds (show (0:ℂ)+a ∉ L.lattice by simpa using ha))]
        with z ez hz h1 h2
      by_cases h : z = 0
      · simp [F,h]
      have h3 := L.ite_eq_one_sub_sq_mul_weierstrassP 0 (zero_mem _) z
      simp [h] at h3
      simp [Finset.sum_range_succ,h0,hd0,smul_eq_mul] at ez
      simp only [F,if_neg (show z ∉ L.lattice from fun e => hz ⟨e,h⟩),
        if_neg (show z-a ∉ L.lattice from h1), if_neg (show z+a ∉ L.lattice from h2),
        ez,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,id_eq,P]
      linear_combination G z * h3
    have H : Differentiable ℂ F := by
      intro x
      by_cases h : x ∈ L.lattice
      · have dd : DifferentiableAt ℂ F (x-x) := by simpa using d0
        apply (dd.comp (f := fun y => y-x) x (differentiableAt_id.sub_const x)).congr_of_eventuallyEq
        exact Eventually.of_forall fun z => by simpa using (per (z-x) x h)
      have dd := ((part11 L a x ha h).sub (part11 L (-a) x hn h)).add
        (((L.analyticOnNhd_weierstrassP x h).differentiableAt.sub_const (P a)).const_mul (2 * Z a))
      apply dd.congr_of_eventuallyEq
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds h] with z hz
      simp only [F,if_neg (show z ∉ L.lattice from hz), B,Z,P,D,Pi.add_apply,Pi.sub_apply,
        sub_neg_eq_add,L.weierstrassP_neg,L.derivWeierstrassP_neg]
      split_ifs <;> ring
    have E := H.apply_eq_apply_of_bounded
      (IsZLattice.isCompact_range_of_periodic L.lattice F H.continuous per).isBounded t a
    have hD : (if a+a ∈ L.lattice then D else 0) = 0 := by
      split_ifs with h
      · have eq := L.derivWeierstrassP_add_coe (-a) ⟨_,h⟩
        simp [L.derivWeierstrassP_neg] at eq
        unfold D
        linear_combination eq / 2
      · rfl
    simpa only [F,if_neg ht,if_neg ha,if_neg hm,if_neg hp,sub_self,if_pos (zero_mem _),
      hD,mul_zero,zero_add,add_zero] using E
  exact part7 part12

