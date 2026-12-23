import OMAStatements.S_mo_300686
import Mathlib
-- mo-300686
-- 2026-12-23T14:59:00Z
-- c657e7b67776d5d4c8ddd0618b9759220aacd9e6
-- Model: GPT-6
open MeasureTheory MeasureTheory.Measure Topology Set Filter Matrix OMA.S_mo_300686
open scoped NNReal ENNReal Pointwise
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300686.main) := by
  classical
  intro H
  let V := Fin 2 → ℚ_[2]
  let G := GL2Qp 2
  letI : MeasurableSpace V := borel V
  haveI : BorelSpace V := ⟨rfl⟩
  let μ : Measure V := addHaar
  let B (r : ℝ) := Metric.closedBall (0 : V) r
  have mem (r : ℝ) (x : V) : x ∈ B r ↔ ‖x‖ ≤ r := by simp [B]
  have pos (r : ℝ) (hr : 0 < r) : 0 < μ.real (B r) :=
    ENNReal.toReal_pos (ne_of_gt ((IsUltrametricDist.isClopen_closedBall _ hr.ne').2.measure_pos μ
      ⟨0, (mem r 0).mpr (by simpa using hr.le)⟩)) (isCompact_closedBall _ _).measure_lt_top.ne
  let δ : ℚ_[2]ˣ →* ℝ≥0 := distribHaarChar V
  have ball (a : ℚ_[2]ˣ) (r : ℝ) : a • B r = B (‖a.val‖ * r) := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem, mem, mem]
    change ‖(↑a⁻¹ : ℚ_[2]) • x‖ ≤ _ ↔ _
    rw [norm_smul, Units.val_inv_eq_inv_val, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr a.ne_zero)]
  have scale (a : ℚ_[2]ˣ) (r : ℝ) :
      μ.real (B (‖a.val‖ * r)) = (δ a : ℝ) * μ.real (B r) := by
    rw [← ball, measureReal_def, ← distribHaarChar_mul μ, ENNReal.toReal_mul]
    rfl
  let t : ℚ_[2]ˣ := Units.mk0 2 (by norm_num)
  have ht : ‖t.val‖ < 1 := by simpa [t] using (Padic.norm_p_lt_one (p := 2))
  let e : V := fun _ => 1
  have he : ‖e‖ = 1 := by change ‖(fun _ : Fin 2 => (1 : ℚ_[2]))‖ = 1; simp [Pi.norm_def, Finset.univ_fin2]
  have dt : δ t ≠ 1 := by
    intro h
    have hh := distribHaarChar_mul μ t (B 1)
    rw [ball, mul_one, show distribHaarChar V t = 1 from h, ENNReal.coe_one, one_mul] at hh
    have hp := ((IsUltrametricDist.isClopen_closedBall (0 : V) one_ne_zero).2.sdiff
      (Metric.isClosed_closedBall (x := (0 : V)) (ε := ‖t.val‖))).measure_pos μ
      ⟨e, (mem _ _).mpr he.le, fun h' => ht.not_ge (he ▸ (mem _ _).mp h')⟩
    change 0 < μ (B 1 \ B ‖t.val‖) at hp
    rw [measure_sdiff (fun x hx => (mem _ _).mpr (((mem _ _).mp hx).trans ht.le))
      Metric.isClosed_closedBall.measurableSet.nullMeasurableSet
      (isCompact_closedBall _ _).measure_lt_top.ne, hh, tsub_self] at hp
    exact lt_irrefl _ hp
  let χ := (Complex.ofRealHom.toMonoidHom.comp ((show ℝ≥0 →* ℝ from ⟨⟨fun x => x.val, rfl⟩, fun _ _ => rfl⟩).comp δ)).toHomUnits
  let c : ℚ_[2]ˣ →* ℂˣ := χ⁻¹
  have cv (a : ℚ_[2]ˣ) : (c a : ℂ) = ((δ a : ℝ) : ℂ)⁻¹ := by
    change (↑(χ a)⁻¹ : ℂ) = _
    rw [Units.val_inv_eq_inv_val]; rfl
  have co : IsOpen (c.ker : Set ℚ_[2]ˣ) := by
    apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    apply mem_of_superset ((IsUltrametricDist.isOpen_sphere (0 : ℚ_[2]) one_ne_zero).preimage
      Units.continuous_val |>.mem_nhds (show (1 : ℚ_[2]ˣ) ∈ _ by simp))
    intro a ha
    have h : ‖a.val‖ = 1 := by simpa using ha
    have h' := scale a 1
    rw [h, one_mul] at h'
    have h'' : (δ a : ℝ) = 1 := mul_right_cancel₀ (pos 1 one_pos).ne' (by rw [one_mul]; exact h'.symm)
    change c a = 1
    apply Units.ext
    simp [cv, h'']
  let C : SmoothChar 2 := ⟨c, co⟩
  let O : SmoothChar 2 := ⟨1, by simp⟩
  have ct : (c t : ℂ) ≠ 1 := by simpa [cv] using dt
  have irr := H 2 O C (fun h => ct (by rw [show c = 1 from congrArg SmoothChar.toFun h.symm]; simp))
  let P := ParabolicInd 2 O C
  let R (g : G) (v : V) := v ᵥ* g.val
  have rm (g h : G) (v : V) : R h (R g v) = R (g*h) v := vecMul_vecMul ..
  have ro (v : V) : R 1 v = v := by simp [R]
  have rc : Continuous (fun p : G × V => R p.1 p.2) := by
    have hc : Continuous (fun p : G × V => p.1.val) := Units.continuous_val.comp continuous_fst
    unfold R vecMul dotProduct
    apply continuous_pi
    intro i
    apply continuous_finsetSum
    intro j _
    exact ((continuous_apply j).comp continuous_snd).mul ((continuous_apply i).comp ((continuous_apply j).comp hc))
  let E (g : G) : V ≃ₜ+ V :=
    { toFun := R g
      invFun := R g⁻¹
      left_inv := fun v => by rw [rm, mul_inv_cancel, ro]
      right_inv := fun v => by rw [rm, inv_mul_cancel, ro]
      map_add' := fun x y => add_vecMul _ x y
      continuous_toFun := rc.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := rc.comp (continuous_const.prodMk continuous_id) }
  let F (v : V) : ℂ := ((μ.real (B ‖v‖) : ℝ) : ℂ)⁻¹
  have hom (a : ℚ_[2]ˣ) (v : V) : F (a • v) = (c a : ℂ) * F v := by
    change F (a.val • v) = _
    simp [F, norm_smul, scale, cv, mul_comm]
  have cont (v : V) (hv : v ≠ 0) : ContinuousAt F v := by
    apply (continuousAt_const (y := F v)).congr
    filter_upwards [(IsUltrametricDist.isOpen_sphere (0 : V) (norm_ne_zero_iff.mpr hv)).mem_nhds
      (show v ∈ Metric.sphere 0 ‖v‖ by simp)] with x hx
    dsimp [F]
    rw [show ‖x‖ = ‖v‖ by simpa using hx]
  let r (g : G) : V := g.val 1
  have rr (g h : G) : r (g*h) = R h (r g) := rfl
  have sur (v : V) (hv : v ≠ 0) : ∃ g, r g = v := by
    by_cases h : v 1 = 0
    · have h' : v 0 ≠ 0 := fun hh => hv (by ext i; fin_cases i <;> assumption)
      exact ⟨GeneralLinearGroup.mkOfDetNeZero !![0,1;v 0,v 1] (by simp [det_fin_two, h']),
        by ext i; fin_cases i <;> rfl⟩
    · exact ⟨GeneralLinearGroup.mkOfDetNeZero !![1,0;v 0,v 1] (by simp [det_fin_two, h]),
        by ext i; fin_cases i <;> rfl⟩
  let U : Subgroup G :=
    { carrier := {g | ∀ v, ‖R g v‖ = ‖v‖}
      one_mem' := fun v => by rw [ro]
      mul_mem' := fun {g h} hg hh v => by rw [← rm, hh _, hg _]
      inv_mem' := fun {g} hg v => by rw [← hg (R g⁻¹ v), rm, inv_mul_cancel, ro] }
  have uo : IsOpen (U : Set G) := by
    obtain ⟨s, _, hs, _, hs1, hb, sub⟩ := generalized_tube_lemma
      (isCompact_singleton (x := (1 : G))) (isCompact_sphere (0 : V) 1)
      (((IsUltrametricDist.isOpen_sphere (0 : V) one_ne_zero)).preimage rc)
      (by
        rintro ⟨g,v⟩ ⟨hg,hv⟩
        change g = 1 at hg
        simpa [hg, ro] using hv)
    apply U.isOpen_of_mem_nhds (g := 1)
    apply mem_of_superset (hs.mem_nhds (hs1 (mem_singleton _)))
    intro g hg v
    by_cases hv : v = 0
    · simp [hv, R]
    obtain ⟨i, _, hi⟩ := Finset.univ.exists_mem_eq_sup Finset.univ_nonempty (fun j => ‖v j‖₊)
    have hn : ‖v‖ = ‖v i‖ := congrArg NNReal.toReal hi
    have hn' := norm_pos_iff.mpr hv
    let a := (v i)⁻¹
    have ha : ‖a‖ * ‖v‖ = 1 := by rw [show ‖a‖ = ‖v‖⁻¹ by rw [hn]; exact norm_inv _, inv_mul_cancel₀ hn'.ne']
    have hv' : a • v ∈ Metric.sphere 0 1 := by simp [norm_smul, ha]
    have hx : ‖R g (a • v)‖ = 1 := by simpa using sub (show (g,a • v) ∈ _ from ⟨hg,hb hv'⟩)
    rw [show R g (a • v) = a • R g v from smul_vecMul .., norm_smul] at hx
    exact mul_left_cancel₀ (left_ne_zero_of_mul (hx.trans_ne one_ne_zero)) (hx.trans ha.symm)
  have fp : F ∘ r ∈ P := by
    refine ⟨?_, U, uo, fun g u hu => ?_⟩
    · intro a d u g
      have hh : r (borelMat 2 a d u * g) = d • r g := by
        ext i
        simp [r, borelMat, Matrix.mul_apply, Fin.sum_univ_two, Units.smul_def]
        rfl
      simp [Function.comp, hh, hom, O, C]
    · simp only [Function.comp_apply, rr, F, show ‖R u (r g)‖ = ‖r g‖ from hu _]
  have pinv (g : G) {f : G → ℂ} (hf : f ∈ P) : (fun x => f (x*g)) ∈ P := by
    obtain ⟨h, K, ho, hk⟩ := hf
    exact ⟨fun a d u x => by dsimp only; rw [mul_assoc, h], K.comap (MulAut.conj g⁻¹).toMonoidHom,
      ho.preimage (show Continuous (fun x : G => g⁻¹ * x * (g⁻¹)⁻¹) by fun_prop),
      fun x u hu => by
        have h' := hk (x*g) (g⁻¹ * u * (g⁻¹)⁻¹) hu
        rw [show (g⁻¹)⁻¹ = g from inv_inv g] at h'
        simpa [mul_assoc] using h'⟩
  let Good (s : Set V) := IsClopen s ∧ IsCompact s ∧ (0 : V) ∈ s
  have gb : Good (B 1) := ⟨IsUltrametricDist.isClopen_closedBall _ one_ne_zero,
    isCompact_closedBall _ _, by simp [B]⟩
  let I (s : Set V) := s.indicator (fun _ => (1 : ℂ))
  let D (s : Set V) (x : V) := I s (t • x) - I s x
  let J (f : V → ℂ) (s : Set V) := ∫ x, f x * D s x ∂μ
  have aux (F : V → ℂ) (cont : ∀ v, v ≠ 0 → ContinuousAt F v) (s u : Set V) (hs : Good s) (hu : Good u) :
      Continuous (fun x => F x * (I s x - I u x)) ∧
      Integrable (fun x => F x * (I s x - I u x)) μ := by
    have hc : Continuous (fun x => F x * (I s x - I u x)) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x = 0
      · subst x
        apply (continuousAt_const (y := (0 : ℂ))).congr
        filter_upwards [hs.1.2.mem_nhds hs.2.2, hu.1.2.mem_nhds hu.2.2] with v hv hw
        simp [I,hv,hw]
      · exact (cont x hx).mul (((hs.1.continuous_indicator continuous_const).sub
          (hu.1.continuous_indicator continuous_const)).continuousAt)
    refine ⟨hc, hc.integrable_of_hasCompactSupport
      (.of_support_subset_isCompact (hs.2.1.union hu.2.1) ?_)⟩
    intro x hx
    by_contra h
    simp [Function.mem_support, I, (not_or.mp h).1, (not_or.mp h).2] at hx
  have tg (s : Set V) (hs : Good s) : Good ((fun x : V => t • x) ⁻¹' s) :=
    ⟨hs.1.preimage (continuous_const_smul _), (Homeomorph.smul t).isCompact_preimage.mpr hs.2.1,
      by simpa using hs.2.2⟩
  have auxD (F : V → ℂ) (cont : ∀ v, v ≠ 0 → ContinuousAt F v) (s : Set V) (hs : Good s) :
      Continuous (fun x => F x * D s x) ∧ Integrable (fun x => F x * D s x) μ := by
    simpa only [D, I, Set.indicator, Set.mem_preimage] using aux F cont _ s (tg s hs) hs
  have js (s : Set V) (hs : Good s) : J F s = J F (B 1) := by
    let L (x : V) := F x * (I s x - I (B 1) x)
    have mp : μ.map (fun x : V => t • x) = δ t⁻¹ • μ := by
      rw [show δ t⁻¹ = _ from (addHaarScalarFactor_smul_eq_distribHaarChar μ t⁻¹).symm,
        ← isAddLeftInvariant_eq_smul_of_regular]
      ext u hu
      rw [Measure.map_apply (continuous_const_smul t).measurable hu, domSMul_apply]
      congr 1
      ext x
      simp [Set.mem_smul_set_iff_inv_smul_mem]
    have eq : ∫ x, L (t • x) ∂μ = (δ t⁻¹) • ∫ x, L x ∂μ := by
      have hh := integral_map_equiv (μ := μ) (Homeomorph.smul t).toMeasurableEquiv L
      change ∫ x, L x ∂μ.map (fun y : V => t • y) = _ at hh
      rw [mp, integral_smul_nnreal_measure] at hh
      exact hh.symm
    have cv' : (c t : ℂ) = ((δ t⁻¹ : ℝ) : ℂ) := by simp [cv]
    have hn : (c t : ℂ) ≠ 0 := (c t).ne_zero
    apply mul_left_cancel₀ hn
    rw [← sub_eq_zero, ← mul_sub]
    unfold J
    rw [← integral_sub (auxD F cont s hs).2 (auxD F cont _ gb).2, ← integral_const_mul]
    have hL : Integrable L μ := (aux F cont _ _ hs gb).2
    have hLt : Integrable (fun x => L (t • x)) μ := by
      have hi := (aux F cont _ _ (tg s hs) (tg _ gb)).2.const_mul (c t : ℂ)
      simpa only [L, hom, mul_assoc, I, Set.indicator, Set.mem_preimage] using hi
    calc
      _ = ∫ x, L (t • x) - (c t : ℂ) * L x ∂μ := by
        congr 1
        funext x
        dsimp only [L,D]
        rw [hom]
        ring
      _ = 0 := by
        rw [integral_sub hLt (hL.const_mul _), integral_const_mul, eq, cv', sub_eq_zero]
        rfl
  let reg (f : V → ℂ) := ∀ v, v ≠ 0 → ContinuousAt f v
  have tr (g : G) : ∃ k : ℂ, ∀ (f : V → ℂ) s, Good s →
      ∃ u, Good u ∧ J (f ∘ R g) s = k * J f u := by
    haveI := (E g).isAddHaarMeasure_map μ
    let k := addHaarScalarFactor (μ.map (E g)) μ
    refine ⟨(k : ℝ), fun f s hs => ?_⟩
    let u := (E g).symm ⁻¹' s
    have gu : Good u := ⟨hs.1.preimage (E g).symm.continuous,
      (E g).symm.toHomeomorph.isCompact_preimage.mpr hs.2.1, by simpa [u] using hs.2.2⟩
    refine ⟨u, gu, ?_⟩
    have dd (x : V) : D u (E g x) = D s x := by
      have hh : t • E g x = E g (t • x) := (smul_vecMul t.val x g.val).symm
      simp [D, hh, I, u, Set.indicator]
    have eq := integral_map_equiv (μ := μ) (E g).toHomeomorph.toMeasurableEquiv
      (fun x => f x * D u x)
    change ∫ x, f x * D u x ∂μ.map (E g) = ∫ x, f (E g x) * D u (E g x) ∂μ at eq
    rw [isAddLeftInvariant_eq_smul_of_regular (μ.map (E g)) μ, integral_smul_nnreal_measure] at eq
    simp_rw [dd] at eq
    exact eq.symm
  have regT (g : G) (f : V → ℂ) (hf : reg f) : reg (f ∘ R g) :=
    fun v hv => (hf (E g v) ((map_ne_zero_iff (E g) (E g).injective).mpr hv)).comp
      (E g).continuous.continuousAt
  have ja (f h : V → ℂ) (hf : reg f) (hh : reg h) (s) (hs : Good s) :
      J (f+h) s = J f s + J h s := by
    simp only [J, Pi.add_apply, add_mul, integral_add (auxD f hf s hs).2 (auxD h hh s hs).2]
  have jm (z : ℂ) (f : V → ℂ) (s) : J (z • f) s = z * J f s := by
    simp only [J, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
  let W : Submodule ℂ (G → ℂ) :=
    { carrier := {h | h ∈ P ∧ ∃ f, reg f ∧ h = f ∘ r ∧ ∀ s, Good s → J f s = 0}
      zero_mem' := ⟨P.zero_mem, 0, fun _ _ => continuousAt_const, rfl, by simp [J]⟩
      add_mem' := by
        rintro h l ⟨hp,f,hf,rfl,jf⟩ ⟨lp,b,hb,rfl,jb⟩
        exact ⟨P.add_mem hp lp, f+b, fun x hx => (hf x hx).add (hb x hx), rfl,
          fun s hs => by rw [ja f b hf hb s hs, jf s hs, jb s hs, add_zero]⟩
      smul_mem' := by
        rintro z h ⟨hp,f,hf,rfl,jf⟩
        exact ⟨P.smul_mem z hp, z • f, fun x hx => continuousAt_const.mul (hf x hx), rfl,
          fun s hs => by rw [jm, jf s hs, mul_zero]⟩ }
  have wi : IsGInvariant 2 W := by
    rintro g h ⟨hp,f,hf,rfl,jf⟩
    refine ⟨pinv g hp, f ∘ R g, regT g f hf, rfl, fun s hs => ?_⟩
    obtain ⟨k,hk⟩ := tr g
    obtain ⟨u,gu,eq⟩ := hk f s hs
    rw [eq, jf u gu, mul_zero]
  have wn : W ≠ ⊥ := by
    intro w
    let g := borelMat 2 t 1 0
    obtain ⟨k,hk⟩ := tr g
    let f := F ∘ R g
    have hf := regT g F cont
    have h : (f + (-k) • F) ∘ r ∈ W := by
      refine ⟨P.add_mem (pinv g fp) (P.smul_mem _ fp), f + (-k) • F,
        fun x hx => (hf x hx).add (continuousAt_const.mul (cont x hx)), rfl, fun s hs => ?_⟩
      obtain ⟨u,gu,eq⟩ := hk F s hs
      rw [ja f ((-k) • F) hf (fun x hx => continuousAt_const.mul (cont x hx)) s hs,
        jm, show J f s = _ from eq, js u gu, js s hs]
      ring
    rw [w, Submodule.mem_bot] at h
    have prop (v : V) (hv : v ≠ 0) : F (R g v) = k * F v := by
      obtain ⟨b,rfl⟩ := sur v hv
      simpa [f, sub_eq_add_neg, ← sub_eq_zero, neg_mul] using congrFun h b
    have fn (v : V) (hv : v ≠ 0) : F v ≠ 0 := by
      simpa [F] using (pos _ (norm_pos_iff.mpr hv)).ne'
    let x : V := ![0,1]
    let y : V := ![1,0]
    have hx : x ≠ 0 := fun h => by simpa [V, x] using congrFun h 1
    have hy : y ≠ 0 := fun h => by simpa [V, y] using congrFun h 0
    have px := prop x hx
    have py := prop y hy
    rw [show R g x = x by ext i; fin_cases i <;> simp [R,g,x,borelMat,vecMul,dotProduct,Fin.sum_univ_two]] at px
    rw [show R g y = t • y by change R g y = t.val • (show Fin 2 → ℚ_[2] from y); ext i; fin_cases i <;> simp [V,R,g,y,borelMat,vecMul,dotProduct,Fin.sum_univ_two,Units.smul_def],
      hom] at py
    exact ct ((mul_right_cancel₀ (fn y hy) py).trans
      (mul_right_cancel₀ (fn x hx) (px.symm.trans (one_mul _).symm)))
  have wp := (irr.2 W (fun _ h => h.1) wi).resolve_left wn
  have hw : F ∘ r ∈ W := wp.symm ▸ fp
  obtain ⟨_,f,_,hf,jf⟩ := hw
  have jz : J F (B 1) = 0 := by
    rw [← jf _ gb]
    unfold J
    congr 1
    funext v
    by_cases h : v = 0
    · simp [D,h]
    obtain ⟨g,rfl⟩ := sur v h
    rw [show F (r g) = f (r g) from congrFun hf g]
  let L (x : V) := F x * D (B 1) x
  have hc : Continuous L := (auxD F cont _ gb).1
  have hi : Integrable L μ := (auxD F cont _ gb).2
  have hp : 0 ≤ fun v => (L v).re := by
    intro x
    by_cases h : x ∈ B 1
    · have h' : t • x ∈ B 1 := by
        apply (mem _ _).mpr
        change ‖t.val • x‖ ≤ 1
        rw [norm_smul]
        exact mul_le_one₀ ht.le (norm_nonneg _) ((mem _ _).mp h)
      simp [L,D,I,h,h']
    · by_cases h' : t • x ∈ B 1
      · simp [L,D,I,h,h',F,measureReal_nonneg]
      · simp [L,D,I,h,h']
  let v : V := t⁻¹ • e
  have vn : 1 < ‖v‖ := by
    change 1 < ‖(↑t⁻¹ : ℚ_[2]) • e‖
    rw [norm_smul, he, mul_one, Units.val_inv_eq_inv_val, norm_inv]
    exact one_lt_inv₀ (norm_pos_iff.mpr t.ne_zero) |>.mpr ht
  have hv : v ∉ B 1 := fun h => vn.not_ge ((mem _ _).mp h)
  have hv' : t • v ∈ B 1 := by simpa [v] using (mem 1 e).mpr he.le
  have hx : (L v).re ≠ 0 := by
    simpa [L,D,I,hv,hv',F] using (pos _ (zero_lt_one.trans vn)).ne'
  have hpos := integral_pos_of_integrable_nonneg_nonzero (f := fun x => (L x).re) (Complex.continuous_re.comp hc) hi.re hp hx
  have heq : ∫ x, (L x).re ∂μ = (∫ x, L x ∂μ).re := integral_re hi
  change 0 < ∫ x, (L x).re ∂μ at hpos
  rw [heq, show ∫ x, L x ∂μ = 0 from jz] at hpos
  exact lt_irrefl _ hpos
