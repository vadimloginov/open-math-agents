import OMAStatements.S_mo_480365
import Mathlib
-- ID: mo-480365
-- UTC: 2026-12-22T17:06:51Z
-- SHA: acc091da5503f7490304e395bd577fb21dffe9fd
-- Model: GPT-6

open OMA.S_mo_480365 MeasureTheory Filter
open scoped ENNReal

open Real

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_480365.main := by
  have step1 (x : ℕ) (y : ℝ) (s : Finset ℕ)
      (hs : ∀ n, n ≤ x → IsSmooth y n → n ∈ s) :
      volume (Covered x y) ≤ (s.card : ℝ≥0∞)^2 * ENNReal.ofReal (2 * approximationRadius x) := by
    let I := fun p : ℕ × ℕ => Set.Icc ((p.1 : ℝ) / p.2 - approximationRadius x)
      ((p.1 : ℝ) / p.2 + approximationRadius x)
    have h : Covered x y ⊆ ⋃ p ∈ s ×ˢ s, I p := by
      rintro t ⟨_, q, ⟨⟨a,b,ha,hb,hsa,hsb,rfl⟩,_⟩,ht⟩
      have hm : (a,b) ∈ s ×ˢ s := Finset.mem_product.mpr ⟨hs a ha hsa, hs b hb hsb⟩
      refine Set.mem_biUnion hm ?_
      change (a : ℝ) / b - _ ≤ t ∧ t ≤ (a : ℝ) / b + _
      rw [abs_le] at ht
      constructor <;> linarith
    refine (measure_mono h).trans ((measure_biUnion_finset_le _ _).trans ?_)
    have he (p : ℕ × ℕ) : volume (I p) = ENNReal.ofReal (2 * approximationRadius x) := by
      dsimp [I]
      rw [Real.volume_Icc]
      congr 1
      ring
    simp [he, Finset.card_product, pow_two]

  have step2 (x : ℕ) (y r : ℝ) (hr : 0 < r) (hu : r ≤ 1) (s : Finset ℕ)
      (hs : ∀ n ∈ s, n ≤ x ∧ IsSmooth y n)
      (hc : ⌊Real.log x / Real.log (1+r)⌋₊ + 1 < s.card) :
      ∃ q ∈ Quotients x y ∩ Set.Icc (1 / 2 : ℝ) 2, 1 < q ∧ q - 1 < r := by
    let d := Real.log (1+r)
    have hd : 0 < d := Real.log_pos (by linarith)
    let f := fun n : ℕ => ⌊Real.log n / d⌋₊
    have hm : Set.MapsTo f (↑s) (↑(Finset.range (f x + 1))) := by
      intro n hn
      obtain ⟨hnx,hnp,_⟩ := hs n hn
      apply Finset.mem_range.mpr
      apply Nat.lt_succ_of_le
      exact Nat.floor_mono (div_le_div_of_nonneg_right
        (Real.log_le_log (by exact_mod_cast hnp) (by exact_mod_cast hnx)) hd.le)
    obtain ⟨a,ha,b,hb,hab,he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (by rw [Finset.card_range]; exact hc) hm
    obtain ⟨m,hm,n,hn,hlt,heq⟩ : ∃ m ∈ s, ∃ n ∈ s, m < n ∧ f m = f n := by
      rcases lt_or_gt_of_ne hab with h|h
      · exact ⟨a,ha,b,hb,h,he⟩
      · exact ⟨b,hb,a,ha,h,he.symm⟩
    have mp : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from (hs m hm).2.1)
    have mn : (m:ℝ) < n := by exact_mod_cast hlt
    have pm : (0:ℝ) < m := by linarith
    have pn := pm.trans mn
    have lo : 1 < (n:ℝ)/m := (one_lt_div pm).mpr mn
    have hi : (n:ℝ)/m < 1+r := by
      apply (Real.log_lt_log_iff (div_pos pn pm) (by linarith)).mp
      rw [Real.log_div pn.ne' pm.ne']
      have h1 : (f m : ℝ) ≤ Real.log m / d := Nat.floor_le (div_nonneg (Real.log_nonneg mp) hd.le)
      have h2 : Real.log n / d < (f n : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [← heq] at h2
      have h3 := (div_lt_iff₀ hd).mp (h2.trans_le (add_le_add_left h1 1))
      rw [add_mul, div_mul_cancel₀ _ hd.ne'] at h3
      change _ < d
      linarith
    exact ⟨_, ⟨⟨n,m,(hs n hn).1,(hs m hm).1,(hs n hn).2,(hs m hm).2,rfl⟩,
      by constructor <;> linarith⟩,lo,by linarith⟩

  have step3 (x Y k : ℕ) (y r : ℝ) (hr : 0 < r) (hu : r ≤ 1)
      (hy : (Y : ℝ) ≤ y) (hx : Y^k ≤ x)
      (hc : ⌊Real.log x / Real.log (1+r)⌋₊ + 1 < Y.primeCounting.choose k) :
      ∃ q ∈ Quotients x y ∩ Set.Icc (1 / 2 : ℝ) 2, 1 < q ∧ q - 1 < r := by
    let S := Y.primesLE.powersetCard k
    let f := fun t : Finset ℕ => ∏ p ∈ t, p
    have hp (t) (ht : t ∈ S) (p) (h : p ∈ t) : p ≤ Y ∧ p.Prime :=
      Nat.mem_primesLE.mp ((Finset.mem_powersetCard.mp ht).1 h)
    have he (t) (ht : t ∈ S) : (f t).primeFactors = t :=
      Nat.primeFactors_prod fun p h => (hp t ht p h).2
    apply step2 x y r hr hu (S.image f)
    · intro n hn
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hn
      have hpos : 0 < f t := Finset.prod_pos fun p h => (hp t ht p h).2.pos
      refine ⟨(Finset.prod_le_pow_card t id Y fun p h => (hp t ht p h).1).trans ?_, hpos, ?_⟩
      · rwa [(Finset.mem_powersetCard.mp ht).2]
      · intro p hpr hdiv
        have h := Nat.mem_primeFactors.mpr ⟨hpr,hdiv,hpos.ne'⟩
        rw [he t ht] at h
        exact le_trans (by exact_mod_cast (hp t ht p h).1 : (p : ℝ) ≤ Y) hy
    · have hi : Set.InjOn f ↑S := by
        intro a ha b hb hab
        rw [← he a ha, ← he b hb, hab]
      rw [Finset.card_image_of_injOn hi, Finset.card_powersetCard, Nat.primesLE_card_eq_primeCounting]
      exact hc

  have step4 (x : ℕ) (y σ : ℝ) (hσ : 0 < σ) (s : Finset ℕ)
      (hs : ∀ n ∈ s, n ≤ x ∧ IsSmooth y n) :
      (s.card : ℝ) * (x : ℝ) ^ (-σ) ≤
        ∏ p ∈ (Finset.range (⌊y⌋₊+1)).filter Nat.Prime, (1 - (p : ℝ)^(-σ))⁻¹ := by
    let f : ℕ →* ℝ := {
      toFun := fun n => (n : ℝ)^(-σ)
      map_one' := by simp
      map_mul' := by
        intro a b
        rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)] }
    let P := Finset.range (⌊y⌋₊+1)
    have hp : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
      intro p h
      change ‖(p : ℝ)^(-σ)‖ < 1
      rw [Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast h.one_lt) (by linarith)
    have hsum := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric hp P).2
    let e : ↥s → ↥(Nat.factoredNumbers P) := fun n => ⟨n.val, by
      obtain ⟨_,hn,h⟩ := hs n n.property
      refine Nat.mem_factoredNumbers.mpr ⟨hn.ne', ?_⟩
      intro p hmem
      obtain ⟨hpr,hdiv⟩ := (Nat.mem_primeFactorsList hn.ne').mp hmem
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (h p hpr hdiv)))⟩
    have hi : Function.Injective e := fun _ _ h => Subtype.ext (congrArg (fun z : ↥(Nat.factoredNumbers P) => z.val) h)
    have ht := Summable.tsum_le_tsum_of_inj (f := fun _ : ↥s => (x : ℝ)^(-σ)) e hi
      (by intro n _; change 0 ≤ (n.val : ℝ)^(-σ); positivity)
      (by
        intro n
        change _ ≤ (n.val : ℝ)^(-σ)
        exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (hs n n.property).2.1)
          (by exact_mod_cast (hs n n.property).1) (by linarith))
      (hasSum_fintype _ |>.summable) hsum.summable
    rw [hsum.tsum_eq, tsum_fintype] at ht
    simpa [f,P] using ht

  have step5 (σ b : ℝ) (hσ : 0 < σ) (hb : 0 < b) (hs : 1 < σ+b) :
      ∃ C : ℝ, ∀ (x : ℕ) (y : ℝ), 0 < y → ∀ s : Finset ℕ,
      (∀ n ∈ s, n ≤ x ∧ IsSmooth y n) →
      (s.card : ℝ) * (x : ℝ)^(-σ) ≤ exp (C*y^b) := by
    let D := 1 - (2 : ℝ)^(-σ)
    have hd : 0 < D := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
    let g := fun n : ℕ => (n : ℝ)^(-σ-b)
    have hg : Summable g := Real.summable_nat_rpow.mpr (by linarith)
    refine ⟨(∑' n, g n) / D, ?_⟩
    intro x y hy s h
    apply (step4 x y σ hσ s h).trans
    let P := (Finset.range (⌊y⌋₊+1)).filter Nat.Prime
    let F := fun p : ℕ => (1 - (p : ℝ)^(-σ))⁻¹
    have hD (p) (hp : p ∈ P) : D ≤ 1 - (p : ℝ)^(-σ) := by
      apply sub_le_sub_left
      exact Real.rpow_le_rpow_of_nonpos (by norm_num)
        (by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le) (by linarith)
    have hf (p) (hp : p ∈ P) : 0 < F p := inv_pos.mpr (hd.trans_le (hD p hp))
    apply (Real.log_le_iff_le_exp (Finset.prod_pos hf)).mp
    rw [Real.log_prod (fun p hp => (hf p hp).ne')]
    calc
      _ ≤ ∑ p ∈ P, g p * y^b / D := by
        apply Finset.sum_le_sum
        intro p hp
        have ht := hd.trans_le (hD p hp)
        have pp : (0 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
        have py : (p : ℝ) ≤ y :=
          (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hp).1))).trans (Nat.floor_le hy.le)
        apply (Real.log_le_sub_one_of_pos (hf p hp)).trans
        calc
          F p - 1 = (p : ℝ)^(-σ) / (1 - (p : ℝ)^(-σ)) := by
            unfold F
            field_simp
            ring
          _ ≤ _ := by
            apply div_le_div₀ (by unfold g; positivity) _ hd (hD p hp)
            calc
              _ = g p * (p : ℝ)^b := by unfold g; rw [← Real.rpow_add pp, sub_add_cancel]
              _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow pp.le py hb.le) (by unfold g; positivity)
      _ = (∑ p ∈ P, g p) * y^b / D := by rw [← Finset.sum_div, ← Finset.sum_mul]
      _ ≤ _ := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (hg.sum_le_tsum P (by intros; unfold g; positivity)) (by positivity)) hd.le

  have step6 (a : ℝ) (ha : 1 < a) (ha' : a < 200/199) :
      Tendsto (fun x : ℕ => volume (Covered x (Real.log x ^ a))) atTop (nhds 0) := by
    classical
    have ap : 0 < a := by linarith
    obtain ⟨b,hb,hb'⟩ := exists_between (show (199:ℝ)/200 < 1/a from (lt_div_iff₀ ap).mpr (by linarith))
    obtain ⟨σ,hσ,hσ'⟩ := exists_between (show 1-b < (1:ℝ)/200 by linarith)
    have sp : 0 < σ := by linarith [(div_lt_one ap).mpr ha]
    obtain ⟨C,hC⟩ := step5 σ b sp (by linarith) (by linarith)
    let t := (σ + 1/200)/2
    have ts : 0 < t-σ := by unfold t; linarith
    have ab : 0 < 1-a*b := by linarith [(lt_div_iff₀ ap).mp hb']
    have hl : Tendsto (fun x : ℕ => log x) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have he := ((tendsto_rpow_atTop ab).comp hl).eventually (eventually_ge_atTop (C/(t-σ)))
    have ht := ((tendsto_rpow_neg_atTop (show 0 < 1/100-2*t by unfold t; linarith)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul 2
    rw [mul_zero] at ht
    have htop := ENNReal.tendsto_ofReal ht
    rw [ENNReal.ofReal_zero] at htop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [he, hl.eventually (eventually_gt_atTop 0), eventually_gt_atTop 1] with x hx hlog hx'
    have xp : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
    let y := log x ^ a
    let s := (Finset.range (x+1)).filter (IsSmooth y)
    have hs : (s.card : ℝ) ≤ (x:ℝ)^t := by
      apply le_of_mul_le_mul_right _ (show 0 < (x:ℝ)^(-σ) by positivity)
      apply (hC x y (by unfold y; positivity) s (by
        intro n hn
        obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hn
        exact ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp h1),h2⟩)).trans
      rw [← Real.rpow_add xp, Real.rpow_def_of_pos xp, Real.exp_le_exp]
      change C/(t-σ) ≤ log x ^ (1-a*b) at hx
      unfold y
      rw [← Real.rpow_mul hlog.le]
      apply (mul_le_mul_of_nonneg_right ((div_le_iff₀ ts).mp hx) (by positivity : 0 ≤ log x ^ (a*b))).trans
      rw [mul_right_comm, ← Real.rpow_add hlog, sub_add_cancel, Real.rpow_one, sub_eq_add_neg]
    refine (step1 x y s (fun n hn h => Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hn),h⟩)).trans ?_
    change _ ≤ ENNReal.ofReal (2 * (x:ℝ)^(-(1/100-2*t)))
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold approximationRadius
    calc
      _ ≤ ((x:ℝ)^t)^2 * (2 * (x:ℝ)^(-1/100:ℝ)) := by gcongr
      _ = _ := by
        rw [show -(1/100-2*t) = t+t+(-1/100) by ring, Real.rpow_add xp, Real.rpow_add xp]
        ring

  have step7 (a b : ℝ) (ha : 1 < a) (hb : 0 < b) (hab : 1+b < a) :
      ∀ᶠ L : ℝ in atTop, 2 * L * L^b ≤ (⌊L^a⌋₊.primeCounting : ℝ) := by
    have ap : 0 < a := by linarith
    have ht := tendsto_rpow_atTop ap
    have h1 := (Real.isLittleO_log_id_atTop.bound (show (0:ℝ) < 1/10 by norm_num))
    have h2 := (isLittleO_log_rpow_atTop (show 0 < a-(1+b) by linarith)).bound
      (show 0 < 1/(8*a) by positivity)
    filter_upwards [ht.eventually (eventually_ge_atTop 10), (show Tendsto (fun x : ℝ => x^a+2) atTop atTop from tendsto_atTop_mono (fun x => by linarith) ht).eventually h1,
      h2, eventually_gt_atTop 1] with L hL hlog hd hl
    have lp : 0 < L := by linarith
    have ll := Real.log_pos hl
    simp only [id_eq, Real.norm_eq_abs] at hlog hd
    rw [abs_of_pos (by positivity : 0 < L^a+2)] at hlog
    rw [abs_of_pos ll, abs_of_pos (by positivity : 0 < L^(a-(1+b)))] at hd
    apply le_trans _ (Chebyshev.pi_ge' (show 1 < L^a by linarith))
    rw [le_div_iff₀ (Real.log_pos (by linarith : 1 < L^a)), Real.log_rpow lp]
    calc
      _ ≤ 2 * L * L^b * (a * (1/(8*a) * L^(a-(1+b)))) := by gcongr
      _ = L^a / 4 := by
        have hh : L^a = L * L^b * L^(a-(1+b)) := by
          rw [show L * L^b = L^(1+b) by rw [Real.rpow_add lp, Real.rpow_one], ← Real.rpow_add lp]
          congr 1
          ring
        conv => rhs; rw [hh]
        field_simp
        ring
      _ ≤ _ := by
        nlinarith [Real.log_two_gt_d9, (le_abs_self (log (L^a+2))).trans hlog]

  have step8 (n k : ℕ) (u : ℝ) (hu : 1 ≤ u) (hn : 2 * k * u ≤ (n:ℝ)) :
      u^k ≤ (n.choose k : ℝ) := by
    have hk : k ≤ n := by exact_mod_cast (show (k : ℝ) ≤ n by nlinarith)
    have he : u * k ≤ ((n + 1 - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      nlinarith
    apply le_trans _ (Nat.pow_le_choose k n)
    rw [le_div_iff₀ (by exact_mod_cast Nat.factorial_pos k : (0:ℝ) < k.factorial)]
    calc
      _ ≤ u^k * (k:ℝ)^k := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith) _)
        exact_mod_cast Nat.factorial_le_pow k
      _ ≤ _ := by rw [← mul_pow]; exact pow_le_pow_left₀ (by exact mul_nonneg (by linarith) (Nat.cast_nonneg _)) he k

  have step9 (c : ℝ) (hc : 1/100 < c) :
      ∀ᶠ x : ℕ in atTop,
      ⌊log x / log (1 + approximationRadius x)⌋₊ + (1:ℝ) < (x:ℝ)^c := by
    have ht := (isLittleO_log_rpow_atTop (show 0 < c-1/100 by linarith)).bound
      (show (0:ℝ) < 1/4 by norm_num)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually ht,
      ((tendsto_rpow_atTop (show 0 < c by linarith)).comp tendsto_natCast_atTop_atTop).eventually
        (eventually_gt_atTop 2), eventually_gt_atTop 1] with x hx h2 h1
    have xp : (1:ℝ) < x := by exact_mod_cast h1
    have xp' : (0:ℝ) < x := by linarith
    have xl := log_pos xp
    change 2 < (x:ℝ)^c at h2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos xl, abs_of_pos (by positivity)] at hx
    let r := approximationRadius x
    have rp : 0 < r := by unfold r approximationRadius; positivity
    have ru : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg xp (by norm_num)
    have hl : r/2 ≤ log (1+r) := by
      have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1+r))
      rw [Real.log_inv, inv_eq_one_div] at hh
      have hi : 1/(1+r) ≤ 1-r/2 := by rw [div_le_iff₀ (by linarith : 0 < 1+r)]; nlinarith
      linarith
    have hz : log x / log (1+r) ≤ (x:ℝ)^c / 2 := by
      rw [div_le_iff₀ (by linarith : 0 < log (1+r))]
      calc
        _ ≤ _ := hx
        _ = (x:ℝ)^c / 2 * (r/2) := by
          unfold r approximationRadius
          rw [show c-1/100 = c+(-1/100) by ring, Real.rpow_add xp']
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
    have hfl := Nat.floor_le (div_nonneg xl.le (by linarith : 0 ≤ log (1+r)))
    change (⌊log x / log (1+r)⌋₊ : ℝ) + 1 < _
    linarith

  have step10 (a : ℝ) (ha : 100/99 < a) :
      ∀ᶠ x : ℕ in atTop, ∃ q ∈ Quotients x (Real.log x ^ a) ∩ Set.Icc (1 / 2 : ℝ) 2,
          1 < q ∧ q - 1 < approximationRadius x := by
    have ap : 0 < a := by linarith
    obtain ⟨b,hb,hb'⟩ := exists_between (show a/100 < a-1 by linarith)
    have bp : 0 < b := by linarith
    obtain ⟨c,hc,hc'⟩ := exists_between (show 1/100 < b/a from (lt_div_iff₀ ap).mpr (by linarith))
    have cp : 0 < b/a-c := by linarith
    have ht : Tendsto (fun x : ℕ => log x) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have he := Real.isLittleO_log_id_atTop.bound (div_pos cp bp)
    filter_upwards [ht.eventually (step7 a b (by linarith) bp (by linarith)),
      ht.eventually he, ht.eventually (eventually_gt_atTop 1),
      (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop (1/a)),
      step9 c hc, eventually_gt_atTop 1] with x hπ hε hL hA hcount hx
    let L := log x
    have lp : 0 < L := by unfold L; linarith
    have ll : 0 < log L := Real.log_pos hL
    have xp : (1:ℝ) < x := by exact_mod_cast hx
    have xp' : (0:ℝ) < x := by linarith
    let k := ⌊L / (a * log L)⌋₊
    have hk : (k : ℝ) ≤ L / (a * log L) := Nat.floor_le (by positivity)
    have hk' : (k : ℝ) ≤ L := hk.trans (div_le_self lp.le (by
      rw [mul_comm]; exact (div_le_iff₀ ap).mp hA))
    have hpow : ⌊L^a⌋₊ ^ k ≤ x := by
      have hreal : (↑⌊L^a⌋₊ : ℝ)^k ≤ (x:ℝ) := by
        apply le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity : 0 ≤ L^a)) k)
        rw [← Real.log_le_log_iff (by positivity) xp', Real.log_pow, Real.log_rpow lp]
        exact (le_div_iff₀ (by positivity : 0 < a * log L)).mp hk
      exact_mod_cast hreal
    apply step3 x ⌊L^a⌋₊ k (L^a) (approximationRadius x) (by unfold approximationRadius; positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg xp (by norm_num)).le (Nat.floor_le (by positivity)) hpow
    have hm : (x:ℝ)^c ≤ (L^b)^k := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow,
        Real.log_rpow lp, Real.log_rpow xp']
      change c * L ≤ _
      change ‖log L‖ ≤ (b/a-c)/b * ‖L‖ at hε
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ll, abs_of_pos lp] at hε
      have hsmall : b * log L ≤ (b/a-c) * L := by
        apply (mul_le_mul_of_nonneg_left hε bp.le).trans
        field_simp
        ring_nf
        exact le_rfl
      have hfloor : L < ((k:ℝ)+1) * (a * log L) :=
        (div_lt_iff₀ (by positivity : 0 < a * log L)).mp (Nat.lt_floor_add_one _)
      have haux := mul_lt_mul_of_pos_left hfloor (div_pos bp ap)
      rw [show b/a * (((k:ℝ)+1) * (a * log L)) = (k+1 : ℝ) * (b * log L) by field_simp] at haux
      linarith
    have hchoose := step8 ⌊L^a⌋₊.primeCounting k (L^b)
      (Real.one_le_rpow hL.le bp.le) (le_trans (by gcongr) hπ)
    exact_mod_cast (hcount.trans_le (hm.trans hchoose))
  exact ⟨step6, step10⟩
