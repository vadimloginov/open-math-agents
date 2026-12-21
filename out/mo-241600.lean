import OMAStatements.S_mo_241600
-- ID: mo-241600
-- UTC: 2026-12-21T08:21:07Z
-- SHA: ae72a1e38c2ba29ee5109985b2a98403f48e40f0
-- Model: GPT-6

open OMA.S_mo_241600 Filter Set MeasureTheory
open scoped Real Topology

set_option maxHeartbeats 2400000 in
theorem OMA.solution : type_of% @OMA.S_mo_241600.main := by
  intro k hk hk'
  have small (L : ℂ) : ∃ N : ℕ, rate k L N < 1 := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hk.le hk').const_mul (bound k L)
    rw [mul_zero] at h
    exact (h.eventually (gt_mem_nhds zero_lt_one)).exists
  have nz (s : ℝ) : 1 - (k:ℂ) * Z s ^ 2 ≠ 0 := by
    intro he
    have hh := congrArg norm (sub_eq_zero.mp he)
    simp [norm_mul, norm_pow, Z, Complex.norm_exp_ofReal_mul_I, abs_of_pos hk] at hh
    linarith
  have wn (s : ℝ) : (weight k s : ℂ) ≠ 0 := by
    simp [weight, nz s]
  have zm (m r : ℕ) : moment k (zeroWave k m) r = 0 := by
    let n := r + (m+1)
    have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by unfold n; omega)
    unfold moment arc
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le]
    trans ∫ s in (0:ℝ)..π, (2:ℂ) * Complex.cos (n * (s:ℂ))
    · apply intervalIntegral.integral_congr
      intro s _
      simp only [zeroWave, ← mul_div_assoc, ← add_div, mul_div_cancel₀ _ (wn s), ← pow_add]
      change Z s ^ n + Z (-s) ^ n = _
      simp only [Z, Complex.cos, Complex.ofReal_neg, ← Complex.exp_nat_mul]
      ring_nf
    · rw [intervalIntegral.integral_const_mul, integral_cos_mul_complex hn]
      simp [Complex.sin_nat_mul_pi]
  have ze (h : ∀ X : Wave, ContinuousOn X arc →
        ((∀ s ∈ arc, action k X s = 0) ↔ ∀ r, moment k X r = 0)) :
        ∀ m, eigen k 0 (zeroWave k m) := by
    intro m
    have hc : ContinuousOn (zeroWave k m) arc := by
      have hw : Continuous (weight k) := by
        unfold weight
        apply Continuous.inv₀
        · unfold Z; fun_prop
        · exact fun s => norm_ne_zero_iff.mpr (nz s)
      apply Continuous.continuousOn
      unfold zeroWave Z
      fun_prop (disch := exact wn _)
    refine ⟨hc, ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, ?_⟩, ?_⟩
    · intro he
      have hf := congrArg Prod.fst he
      simpa [zeroWave, Z, wn] using hf
    · simpa using (h _ hc).mpr (zm m)

  have zn (s : ℝ) : ‖Z s‖ = 1 := by simp [Z]
  have hw : Continuous (weight k) := by
    unfold weight
    apply Continuous.inv₀
    · unfold Z; fun_prop
    · exact fun s => norm_ne_zero_iff.mpr (nz s)
  let R := (Real.sqrt k : ℂ)
  have rn : R ≠ 0 := by unfold R; exact_mod_cast (Real.sqrt_pos.mpr hk).ne'
  have rs : R^2 = (k:ℂ) := by unfold R; norm_cast; exact Real.sq_sqrt hk.le
  have zi (s : ℝ) : Z (-s) = (Z s)⁻¹ := by simp [Z, Complex.exp_neg]
  have zne (s : ℝ) : Z s ≠ 0 := Complex.exp_ne_zero _
  let K := fun (z w : ℂ) => (1 - k*z*w)⁻¹ * (z-w)
  have kr (z w : ℂ) (hz : ‖z‖ = 1) (hw' : ‖w‖ = 1) : ‖(k:ℂ)*z*w‖ < 1 := by
    simpa [hz,hw',abs_of_pos hk] using hk'
  have kn (z w : ℂ) (hz : ‖z‖ = 1) (hw' : ‖w‖ = 1) : 1 - (k:ℂ)*z*w ≠ 0 := by
    have hh := kr z w hz hw'
    intro he
    rw [← sub_eq_zero.mp he, norm_one] at hh
    exact lt_irrefl _ hh
  have act (X : Wave) (hc : ContinuousOn X arc) (t : ℝ) :
      action k X t = (series k (moment k X) (Z (-t)), -series k (moment k X) (Z t)) := by
    unfold Wave at X
    let A := fun (j : ℕ) (s : ℝ) => (weight k s : ℂ) *
      (Z s ^ j * (X s).1 + Z (-s) ^ j * (X s).2)
    have ca (j : ℕ) : ContinuousOn (A j) arc := by unfold A Z; fun_prop
    have ia (j : ℕ) : IntegrableOn (A j) arc := (ca j).integrableOn_compact isCompact_Icc
    let B := fun s => ‖(weight k s : ℂ)‖ * (‖(X s).1‖ + ‖(X s).2‖)
    have cb : ContinuousOn B arc := by unfold B; fun_prop
    obtain ⟨D,hd⟩ := isCompact_Icc.exists_bound_of_continuousOn (show ContinuousOn B (Icc 0 π) from cb)
    have ab (j : ℕ) (s : ℝ) (hs : s ∈ arc) : ‖A j s‖ ≤ D := by
      apply le_trans _ (hd s hs)
      unfold A B
      rw [norm_mul, Real.norm_of_nonneg (by positivity)]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply (norm_add_le _ _).trans
      simp [norm_pow, zn]
    let F := fun (z : ℂ) (s : ℝ) => (weight k s : ℂ) *
      (K z (Z s) * (X s).1 + K z (Z (-s)) * (X s).2)
    have sf (z : ℂ) (hz : ‖z‖ = 1) : series k (moment k X) z = C k * ∫ s in arc, F z s := by
      let g := fun (j : ℕ) (s : ℝ) => (k:ℂ)^j * (z^(j+1) * A j s - z^j * A (j+1) s)
      have hg (j : ℕ) : ContinuousOn (g j) arc := by unfold g; fun_prop
      have lim (s : ℝ) : HasSum (fun j => g j s) (F z s) := by
        have aux (w x : ℂ) (h : ‖w‖ = 1) :=
          (hasSum_geometric_of_norm_lt_one (kr z w hz h)).mul_right ((z-w)*x)
        convert ((aux (Z s) (X s).1 (zn s)).add
          (aux (Z (-s)) (X s).2 (zn _))).mul_left (weight k s : ℂ) using 1
        · rfl
        · ext j
          simp only [g,A,mul_pow,pow_succ]
          ring
        · unfold F K; ring
      have su := (summable_geometric_of_lt_one hk.le hk').mul_right (D+D)
      have hh : HasSum (fun j => ∫ s in arc, g j s) (∫ s in arc, F z s) := by
        apply hasSum_integral_of_dominated_convergence (F := g) (f := F z)
          (fun j _ => k^j * (D+D))
        · exact fun j => (hg j).aestronglyMeasurable measurableSet_Icc
        · intro j
          filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with s hs
          unfold g
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hk.le]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply (norm_sub_le _ _).trans
          simpa only [norm_mul,norm_pow,hz,one_pow,one_mul] using
            (show ‖z^(j+1) * A j s‖ + ‖z^j * A (j+1) s‖ ≤ D+D by
              simpa [norm_pow,hz] using add_le_add (ab j s hs) (ab (j+1) s hs))
        · exact Eventually.of_forall fun _ => su
        · exact integrableOn_const (hs := measure_Icc_lt_top.ne)
        · exact Eventually.of_forall lim
      unfold series
      rw [← hh.tsum_eq]
      congr 1
      apply tsum_congr
      intro j
      unfold g
      rw [integral_const_mul, integral_sub ((ia j).const_mul _) ((ia (j+1)).const_mul _),
        integral_const_mul, integral_const_mul]
      rfl

    have alg (s : ℝ) :
        row1 k (snArc k t) (snArc k s) (X s).1 (X s).2 =
          R * (K (Z (-t)) (Z s) * (X s).1 + K (Z (-t)) (Z (-s)) * (X s).2) ∧
        row2 k (snArc k t) (snArc k s) (X s).1 (X s).2 =
          -R * (K (Z t) (Z s) * (X s).1 + K (Z t) (Z (-s)) * (X s).2) := by
      unfold row1 row2 snArc K
      rw [zi t, zi s]
      change _ / (Z t / R - k * (Z s / R)) * _ + _ = _ ∧ _
      generalize (X s).1 = x
      generalize (X s).2 = y
      simp only [← show R = (Real.sqrt k : ℂ) from rfl, ← rs]
      have ht := zne t
      have hs := zne s
      constructor <;> field_simp <;> ring_nf <;> simp only [show ∀ a b : ℂ, -a + b = -(a-b) by intros; ring, inv_neg] <;> ring
    unfold action
    rw [sf _ (zn _), sf _ (zn _)]
    unfold C
    rw [mul_assoc, mul_assoc (k:ℂ) _ (∫ s in arc, F (Z t) s), ← mul_neg, ← neg_mul,
      ← integral_const_mul (Real.sqrt k : ℂ), ← integral_const_mul (-(Real.sqrt k : ℂ))]
    congr 2 <;> apply setIntegral_congr_fun measurableSet_Icc <;> intro s hs
    · dsimp only; rw [(alg s).1]; unfold F R; ring
    · dsimp only; rw [(alg s).2]; unfold F R; ring
  suffices h : ∀ X : Wave, ContinuousOn X arc →
        ((∀ s ∈ arc, action k X s = 0) ↔ ∀ r, moment k X r = 0) by
    refine ⟨h, ze h, fun L hL => ⟨small L, ?_⟩⟩
    intro N hr
    have hr0 : 0 ≤ rate k L N := by unfold rate bound; positivity
    have kp : 0 < 1-k := sub_pos.mpr hk'
    have zn (s : ℝ) : ‖Z s‖ = 1 := by simp [Z]
    have jn (r j : ℕ) : ‖J k r j‖ ≤ (1-k)⁻¹ * 2 * π := by
      unfold J
      have vol : volume.real arc = π := by simp [arc, Real.volume_real_Icc, Real.pi_pos.le]
      nth_rw 1 [← vol]
      apply norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top
      intro s _
      rw [norm_mul, Complex.norm_real]
      apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
      · have hh := norm_sub_norm_le (1:ℂ) ((k:ℂ) * Z s ^ 2)
        simp [zn, norm_pow, abs_of_pos hk] at hh
        rw [weight, Real.norm_of_nonneg (by positivity)]
        exact inv_anti₀ kp (by linarith)
      · apply (norm_sub_le _ _).trans
        simp [norm_pow, zn]
        norm_num
    have sn (m : SeqC) (D : ℝ) (hd : 0 ≤ D) (hm : ∀ j, ‖m j‖ ≤ D)
        (a : ℕ) (ha : ∀ j < a, m (j+1) = 0 ∧ m j = 0) (r : ℕ) :
        ‖step k L m r‖ ≤ bound k L * k^a * D := by
      let f := fun j : ℕ => (k:ℂ)^j * (J k r (j+1) * m j - J k r j * m (j+1))
      let B := (1-k)⁻¹ * 2 * π
      have hf (j : ℕ) : ‖f j‖ ≤ k^j * (B*D + B*D) := by
        unfold f
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hk.le]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply (norm_sub_le _ _).trans
        simp only [norm_mul]
        exact add_le_add (mul_le_mul (jn _ _) (hm _) (norm_nonneg _) (by unfold B; positivity))
          (mul_le_mul (jn _ _) (hm _) (norm_nonneg _) (by unfold B; positivity))
      have hs := (summable_geometric_of_lt_one hk.le hk').mul_right (B*D+B*D)
      have fs : Summable f := Summable.of_norm_bounded hs hf
      have hz : ∑ j ∈ Finset.range a, f j = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        obtain ⟨h1,h2⟩ := ha j (Finset.mem_range.mp hj)
        simp [f,h1,h2]
      change ‖C k / L * ∑' j, f j‖ ≤ _
      rw [norm_mul, ← fs.sum_add_tsum_nat_add a, hz, zero_add]
      have ht := (summable_nat_add_iff a).mpr fs
      apply le_trans (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm ht.norm) (norm_nonneg _))
      have hg := (summable_geometric_of_lt_one hk.le hk').mul_right (k^a * (B*D+B*D))
      have hu := ht.norm.tsum_le_tsum (fun j => show ‖f (j+a)‖ ≤ k^j * (k^a * (B*D+B*D)) by
        simpa [pow_add, mul_assoc] using hf (j+a)) hg
      apply le_trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
      rw [tsum_mul_right, tsum_geometric_of_lt_one hk.le hk']
      unfold B bound
      exact le_of_eq (by rw [div_eq_mul_inv _ ((1-k)^2), ← inv_pow]; ring)
    suffices estimate : ∀ (i : Fin (N+1)) (r b : ℕ),
        ‖term k L i b r‖ ≤ bound k L * rate k L N ^ b by
      refine ⟨fun i r => ⟨?_, estimate i r⟩, ?_⟩
      · exact (Summable.of_norm_bounded
          ((summable_geometric_of_lt_one hr0 hr).mul_left (bound k L))
          (estimate i r)).hasSum
      suffices rep : ∀ X : Wave, eigen k L X ↔ ∃ y : Fin (N+1) → ℂ, y ≠ 0 ∧
          (secular k L N).mulVec y = 0 ∧ EqOn X (build k L (lift k L y)) arc by
        refine ⟨?_, rep⟩
        rw [← Matrix.exists_mulVec_eq_zero_iff]
        constructor
        · rintro ⟨X,hX⟩
          obtain ⟨y,hy,he,_⟩ := (rep X).mp hX
          exact ⟨y,hy,he⟩
        · rintro ⟨y,hy,he⟩
          exact ⟨_, (rep _).mpr ⟨y,hy,he,Set.eqOn_refl _ _⟩⟩
      have bp : 0 ≤ bound k L := by unfold bound; positivity
      have lin {ι : Type} [Countable ι] (u : ι → SeqC) (d : ι → ℝ)
          (sd : Summable d) (hu : ∀ i j, ‖u i j‖ ≤ d i) (r : ℕ) :
          step k L (fun j => ∑' i, u i j) r = ∑' i, step k L (u i) r := by
        let B := (1-k)⁻¹ * 2 * π
        have pb : 0 ≤ B := by unfold B; positivity
        have pd : 0 ≤ d := fun i => (norm_nonneg _).trans (hu i 0)
        let f := fun (i : ι) (j : ℕ) => (k:ℂ)^j *
          (J k r (j+1) * u i j - J k r j * u i (j+1))
        have fs : Summable (fun p : ι × ℕ => f p.1 p.2) := by
          apply Summable.of_norm_bounded (sd.mul_of_nonneg
            ((summable_geometric_of_lt_one hk.le hk').mul_right (B+B)) pd
              (fun j => mul_nonneg (pow_nonneg hk.le j) (add_nonneg pb pb)))
          rintro ⟨i,j⟩
          change ‖f i j‖ ≤ d i * (k^j * (B+B))
          unfold f
          rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hk.le,
            show d i * (k^j * (B+B)) = k^j * (B*d i+B*d i) by ring]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply (norm_sub_le _ _).trans
          simp only [norm_mul]
          exact add_le_add (mul_le_mul (jn _ _) (hu _ _) (norm_nonneg _) pb)
            (mul_le_mul (jn _ _) (hu _ _) (norm_nonneg _) pb)
        have us (j : ℕ) : Summable (fun i => u i j) :=
          Summable.of_norm_bounded sd (fun i => hu i j)
        unfold step
        rw [tsum_mul_left]
        congr 1
        change _ = ∑' i, ∑' j, f i j
        refine Eq.trans ?_ (show (∑' j, ∑' i, f i j) = ∑' i, ∑' j, f i j from Summable.tsum_comm (f := f) fs)
        apply tsum_congr
        intro j
        unfold f
        rw [tsum_mul_left, ((us j).mul_left _).tsum_sub ((us (j+1)).mul_left _),
          tsum_mul_left,tsum_mul_left]
      let T := tailStep k L N
      let cut := fun (m : SeqC) (j : ℕ) => if N < j then m j else 0
      have add (a b : SeqC) (A B : ℝ) (ha : ∀ j, ‖a j‖ ≤ A)
          (hb : ∀ j, ‖b j‖ ≤ B) (r : ℕ) :
          step k L (a+b) r = step k L a r + step k L b r := by
        have hh := lin (fun i : Bool => if i then a else b)
          (fun i => if i then A else B) (hasSum_fintype _).summable (by
            intro i j; cases i; exact hb j; exact ha j) r
        simpa [tsum_fintype, Fintype.sum_bool, Pi.add_def] using hh
      have sm (a : SeqC) (c : ℂ) (r : ℕ) :
          step k L (c • a) r = c * step k L a r := by
        unfold step
        rw [mul_left_comm c, ← tsum_mul_left (a := c)]
        congr 1
        apply tsum_congr
        intro j
        simp only [Pi.smul_apply,smul_eq_mul]
        ring
      let q := rate k L N
      let U := bound k L * (1-q)⁻¹
      have gs := (summable_geometric_of_lt_one hr0 hr).mul_left (bound k L)
      have cb (i : Fin (N+1)) (r : ℕ) : ‖column k L i r‖ ≤ U := by
        have su := Summable.of_norm_bounded gs (estimate i r)
        apply (norm_tsum_le_tsum_norm su.norm).trans
        apply (su.norm.tsum_le_tsum (estimate i r) gs).trans
        rw [tsum_mul_left,tsum_geometric_of_lt_one hr0 hr]
      have col (i : Fin (N+1)) (r : ℕ) :
          column k L i r = step k L (inc i) r + T (column k L i) r := by
        have hh := lin (fun b => cut (term k L i b)) _ gs (by
          intro b j; unfold cut; split
          · exact estimate i j b
          · rw [norm_zero]; exact mul_nonneg bp (pow_nonneg hr0 b)) r
        have eq : (fun j => ∑' b, cut (term k L i b) j) = cut (column k L i) := by
          funext j
          unfold cut column
          by_cases h : N < j <;> simp [h]
        rw [eq] at hh
        change column k L i r = _ + step k L (cut (column k L i)) r
        rw [hh]
        have su := Summable.of_norm_bounded gs (estimate i r)
        unfold column
        rw [su.tsum_eq_zero_add]
        congr 1
        apply tsum_congr
        intro b
        rw [term,Function.iterate_succ_apply']
        rfl
      let head := fun (y : Fin (N+1) → ℂ) (j : ℕ) => ∑ i, y i * inc i j
      let V := fun y : Fin (N+1) → ℂ => ∑ i, ‖y i‖ * U
      have lb (y : Fin (N+1) → ℂ) (r : ℕ) : ‖lift k L y r‖ ≤ V y := by
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (cb i r) (norm_nonneg _)
      have lf (y : Fin (N+1) → ℂ) (r : ℕ) :
          lift k L y r = step k L (head y) r + T (lift k L y) r := by
        have h1 := lin (fun i => y i • inc i) (fun i => ‖y i‖) (hasSum_fintype _).summable (by
          intro i j
          simp only [Pi.smul_apply,smul_eq_mul,inc]
          split <;> simp) r
        have h2 := lin (fun i => y i • cut (column k L i)) (fun i => ‖y i‖ * U)
          (hasSum_fintype _).summable (by
            intro i j
            rw [Pi.smul_apply,smul_eq_mul,norm_mul]
            apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
            unfold cut; split
            · exact cb _ _
            · rw [norm_zero]; exact (norm_nonneg _).trans (cb i j)) r
        simp only [tsum_fintype,sm,Pi.smul_apply,smul_eq_mul] at h1 h2
        have eq : (fun j => ∑ i, y i * cut (column k L i) j) = cut (lift k L y) := by
          funext j
          unfold cut lift
          by_cases h : N < j <;> simp [h]
        rw [eq] at h2
        change _ = step k L (fun j => ∑ i, y i * inc i j) r + step k L (cut (lift k L y)) r
        rw [h1,h2,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [col i r,mul_add]
        rfl
      let pre := fun (m : SeqC) (i : Fin (N+1)) => m i.val
      have splitm (m : SeqC) : m = head (pre m) + cut m := by
        funext j
        simp only [Pi.add_apply,head,pre,inc,cut]
        split
        · rename_i h
          rw [Finset.sum_eq_zero,zero_add]
          intro i _
          rw [if_neg (by omega),mul_zero]
        · rename_i h
          rw [Finset.sum_eq_single (⟨j,by omega⟩ : Fin (N+1))]
          · simp
          · intro i _ ne
            rw [if_neg (by intro eq; apply ne; exact Fin.ext eq.symm),mul_zero]
          · simp


      have decomp (m : SeqC) (D : ℝ) (hm : ∀ j, ‖m j‖ ≤ D) (r : ℕ) :
          step k L m r = step k L (head (pre m)) r + T m r := by
        have hp := (norm_nonneg _).trans (hm 0)
        have hcut (j : ℕ) : ‖cut m j‖ ≤ D := by
          unfold cut; split; exact hm _; simpa using hp
        have he : head (pre m) = m - cut m := eq_sub_of_add_eq (splitm m).symm
        have hh := add (head (pre m)) (cut m) (D+D) D (by
          intro j; rw [he,Pi.sub_apply]
          exact (norm_sub_le _ _).trans (add_le_add (hm j) (hcut j))) hcut r
        rw [← splitm m] at hh
        exact hh
      have uniq (m : SeqC) (D : ℝ) (hm : ∀ j, ‖m j‖ ≤ D) (fixm : step k L m = m) :
          m = lift k L (pre m) := by
        let y := pre m
        let v := lift k L y
        let d := m - v
        have db (j : ℕ) : ‖d j‖ ≤ D + V y :=
          (norm_sub_le _ _).trans (add_le_add (hm j) (lb y j))
        have cutb (u : SeqC) (A : ℝ) (hu : ∀ j, ‖u j‖ ≤ A) (j : ℕ) : ‖cut u j‖ ≤ A := by
          unfold cut; split; exact hu _
          rw [norm_zero]; exact (norm_nonneg _).trans (hu j)
        have df (r : ℕ) : d r = step k L (cut d) r := by
          have hh := add (cut d) (cut v) _ _ (cutb _ _ db) (cutb _ _ (lb y)) r
          have he : cut d + cut v = cut m := by
            funext j; simp [cut,d]; split <;> simp
          rw [he] at hh
          have h1 := decomp m D hm r
          rw [fixm] at h1
          have h2 := lf y r
          change m r = step k L (head y) r + step k L (cut m) r at h1
          change v r = step k L (head y) r + step k L (cut v) r at h2
          change m r - v r = _
          linear_combination h1 - h2 + hh
        have est (n : ℕ) (j : ℕ) : ‖d j‖ ≤ q^n * (D + V y) := by
          induction n generalizing j with
          | zero => simpa using db j
          | succ n ih =>
            rw [df j]
            apply le_trans (sn _ _ ((norm_nonneg _).trans (ih 0)) (cutb _ _ ih) N _ j)
            · unfold q rate; rw [pow_succ]; exact le_of_eq (by ring)
            · intro l hl
              simp [cut,show ¬N < l+1 by omega,show ¬N < l by omega]
        funext j
        apply sub_eq_zero.mp
        apply norm_le_zero_iff.mp
        have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr).mul_const (D+V y)
        rw [zero_mul] at ht
        exact ge_of_tendsto ht (Eventually.of_forall (fun n => est n j))
      have sec (y : Fin (N+1) → ℂ) : (secular k L N).mulVec y = 0 ↔ y = pre (lift k L y) := by
        rw [secular, Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero]
        simp [funext_iff,Matrix.mulVec,dotProduct,pre,lift,mul_comm]

      have bridge (m : SeqC) (D : ℝ) (hm : ∀ j, ‖m j‖ ≤ D) :
          Continuous (build k L m) ∧ moment k (build k L m) = step k L m := by
        let g := fun (j : ℕ) (s : ℝ) => (k:ℂ)^j * (Z s^(j+1) * m j - Z s^j * m (j+1))
        have cg (j : ℕ) : Continuous (g j) := by unfold g Z; fun_prop
        have gb (j : ℕ) (s : ℝ) : ‖g j s‖ ≤ k^j * (D+D) := by
          unfold g
          rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hk.le]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply (norm_sub_le _ _).trans
          simpa [zn,norm_pow] using add_le_add (hm j) (hm (j+1))
        have su := (summable_geometric_of_lt_one hk.le hk').mul_right (D+D)
        have cs : Continuous (fun s => series k m (Z s)) :=
          continuous_const.mul (continuous_tsum cg su gb)
        constructor
        · exact ((cs.comp continuous_neg).div_const L).prodMk (cs.neg.div_const L)
        funext r
        let P := fun (j : ℕ) (s : ℝ) => (weight k s : ℂ) *
          (Z s ^ r * Z (-s) ^ j - Z (-s) ^ r * Z s ^ j)
        let G := fun (j : ℕ) (s : ℝ) => (weight k s : ℂ) *
          (Z s ^ r * g j (-s) - Z (-s)^r * g j s)
        have cp (j : ℕ) : IntegrableOn (P j) arc := by
          have hp : Continuous (P j) := by unfold P Z; fun_prop
          exact hp.continuousOn.integrableOn_compact isCompact_Icc
        have cG (j : ℕ) : Continuous (G j) := by unfold G g Z; fun_prop
        obtain ⟨W,hW⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (show ContinuousOn (weight k) (Icc 0 π) from hw.continuousOn)
        have lim (s : ℝ) : HasSum (fun j => G j s)
            ((weight k s : ℂ) * (Z s ^ r * (∑' j, g j (-s)) - Z (-s)^r * (∑' j, g j s))) := by
          have hh (t : ℝ) := (Summable.of_norm_bounded su (fun j => gb j t)).hasSum
          exact (((hh (-s)).mul_left _).sub ((hh s).mul_left _)).mul_left _
        let H := fun s => (weight k s : ℂ) * (Z s ^ r * (∑' j, g j (-s)) - Z (-s)^r * (∑' j, g j s))
        have hh : HasSum (fun j => ∫ s in arc, G j s) (∫ s in arc, H s) := by
          apply hasSum_integral_of_dominated_convergence (F := G) (f := H)
            (fun j _ => W * (k^j*(D+D)+k^j*(D+D)))
          · exact fun j => (cG j).aestronglyMeasurable
          · intro j
            filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with s hs
            unfold G
            rw [norm_mul,Complex.norm_real]
            apply mul_le_mul (hW s hs) _ (norm_nonneg _) ((norm_nonneg _).trans (hW s hs))
            apply (norm_sub_le _ _).trans
            simpa [zn,norm_pow] using add_le_add (gb j (-s)) (gb j s)
          · exact Eventually.of_forall fun _ => (su.add su).mul_left W
          · exact integrableOn_const (hs := measure_Icc_lt_top.ne)
          · exact Eventually.of_forall lim
        unfold step
        trans C k / L * ∫ s in arc, H s
        · unfold moment
          rw [← integral_const_mul]
          apply setIntegral_congr_fun measurableSet_Icc
          intro s _
          simp only [build,series,H,g]
          ring
        rw [← hh.tsum_eq]
        congr 1
        apply tsum_congr
        intro j
        have eg : G j = fun s => (k:ℂ)^j * (P (j+1) s * m j - P j s * m (j+1)) := by
          funext s; unfold G g P; ring
        rw [eg, integral_const_mul, integral_sub ((cp _).mul_const _) ((cp _).mul_const _),
          integral_mul_const, integral_mul_const]
        rfl

      have me (X Y : Wave) (he : EqOn X Y arc) : moment k X = moment k Y := by
        funext j
        apply setIntegral_congr_fun measurableSet_Icc
        intro s hs
        dsimp only
        rw [he hs]
      have ea (X : Wave) (hc : ContinuousOn X arc) (s : ℝ) :
          action k X s = L • X s ↔ X s = build k L (moment k X) s := by
        rw [act X hc]
        simp only [build, Prod.ext_iff,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,eq_div_iff hL]
        constructor <;> rintro ⟨a,b⟩ <;> constructor <;> first | exact a | exact b | linear_combination -a | linear_combination -b
      intro X
      constructor
      · rintro ⟨hc,⟨s,hs,hn⟩,he⟩
        have eq : EqOn X (build k L (moment k X)) arc := fun t ht => (ea X hc t).mp (he t ht)

        unfold Wave at X
        let B := fun s => ‖(weight k s : ℂ)‖ * (‖(X s).1‖ + ‖(X s).2‖)
        have cb : ContinuousOn B arc := by unfold B; fun_prop
        obtain ⟨D,hd⟩ := isCompact_Icc.exists_bound_of_continuousOn (show ContinuousOn B (Icc 0 π) from cb)
        have mb (j : ℕ) : ‖moment k X j‖ ≤ D * π := by
          have vol : volume.real arc = π := by simp [arc, Real.volume_real_Icc, Real.pi_pos.le]
          rw [← vol]
          apply norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top
          intro s hs
          apply le_trans _ (hd s hs)
          unfold B
          rw [norm_mul, Real.norm_of_nonneg (by positivity)]
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          apply (norm_add_le _ _).trans
          simp [norm_pow, zn]
        have fixm := (bridge _ _ mb).2.symm.trans (me _ _ eq).symm
        have e := uniq _ _ mb fixm
        refine ⟨pre (moment k X), ?_, (sec _).mpr (congrArg pre e), ?_⟩
        · intro hy
          rw [hy] at e
          apply hn
          rw [eq hs,e]
          simp [build,series,lift]
        · exact eq.trans (by rw [← e]; exact Set.eqOn_refl _ _)
      · rintro ⟨y,hy,hs,he⟩
        have sy := (sec y).mp hs
        have fixm : step k L (lift k L y) = lift k L y := by
          funext j
          rw [decomp _ _ (lb y) j, ← sy]
          exact (lf y j).symm
        obtain ⟨hc,hm⟩ := bridge _ _ (lb y)
        have mx := (me _ _ he).trans (hm.trans fixm)
        have cx := hc.continuousOn.congr he
        refine ⟨cx, ?_, fun s h => (ea X cx s).mpr ?_⟩
        · by_contra! hz
          apply hy
          rw [sy, ← mx]
          have he0 : EqOn X (fun _ => 0) arc := fun s h => hz s h
          rw [me _ _ he0]
          funext i
          simp [pre,moment]
        · rw [mx]
          exact he h

    intro i r b
    induction b generalizing r with
    | zero =>
      rw [pow_zero,mul_one]
      simpa [term] using sn (inc i) 1 zero_le_one
        (by intro j; unfold inc; split <;> simp) 0 (by intros; omega) r
    | succ b ih =>
      rw [term, Function.iterate_succ_apply']
      change ‖step k L (fun j => if N < j then term k L i b j else 0) r‖ ≤ _
      rw [pow_succ]
      have hp : 0 ≤ bound k L * rate k L N ^ b := by unfold bound; positivity
      apply le_trans (sn _ _ hp _ N _ r)
      · unfold rate; exact le_of_eq (by ring)
      · intro j; split
        · exact ih j
        · simpa using hp
      · intro j hj
        simp [show ¬N < j+1 by omega, show ¬N < j by omega]
  intro X hc
  constructor
  case mpr =>
    intro h s _
    rw [act X hc]
    simp [series,h]
  intro hx
  let m := moment k X
  have cn : C k ≠ 0 := mul_ne_zero (by exact_mod_cast hk.ne') rn
  have hv (s : ℝ) (hs : s ∈ arc) :
      series k m (Z s) = 0 ∧ series k m (Z (-s)) = 0 := by
    have hh := hx s hs
    rw [act X hc] at hh
    simpa [Prod.ext_iff,and_comm,m] using hh
  have orth (a b : ℕ) :
      (∫ s in arc, (Z s ^ a * Z (-s) ^ b + Z (-s) ^ a * Z s ^ b)) =
        if a = b then (2:ℂ)*π else 0 := by
    by_cases hab : a = b
    · subst a
      simp only [zi,inv_pow, mul_inv_cancel₀ (pow_ne_zero _ (zne _)),
        inv_mul_cancel₀ (pow_ne_zero _ (zne _)),if_true]
      simp [arc,MeasureTheory.setIntegral_const,Real.volume_real_Icc,Real.pi_pos.le,
        Complex.real_smul]
      ring
    rw [if_neg hab]
    let d := (a : ℂ) - b
    have dn : d ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab)
    unfold arc
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le]
    trans ∫ s in (0:ℝ)..π, (2:ℂ) * Complex.cos (d * (s:ℂ))
    · apply intervalIntegral.integral_congr
      intro s _
      simp only [Z, Complex.cos, Complex.ofReal_neg, ← Complex.exp_nat_mul, ← Complex.exp_add,d]
      ring_nf
    · rw [intervalIntegral.integral_const_mul, integral_cos_mul_complex dn]
      simp [d,sub_mul,Complex.sin_sub,Complex.sin_nat_mul_pi]
  unfold Wave at X
  let B := fun s => ‖(weight k s : ℂ)‖ * (‖(X s).1‖ + ‖(X s).2‖)
  have cb : ContinuousOn B arc := by unfold B; fun_prop
  obtain ⟨D,hd⟩ := isCompact_Icc.exists_bound_of_continuousOn (show ContinuousOn B (Icc 0 π) from cb)
  have mb (j : ℕ) : ‖m j‖ ≤ D * π := by
    have vol : volume.real arc = π := by simp [arc, Real.volume_real_Icc, Real.pi_pos.le]
    rw [← vol]
    apply norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top
    intro s hs
    apply le_trans _ (hd s hs)
    unfold B
    rw [norm_mul, Real.norm_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (norm_add_le _ _).trans
    simp [norm_pow, zn]
  have coeff (n : ℕ) :
      HasSum (fun j : ℕ => (k:ℂ)^j * ((if j+1 = n then (2:ℂ)*π else 0) * m j -
        (if j = n then (2:ℂ)*π else 0) * m (j+1))) 0 := by
    let P := fun (j : ℕ) (s : ℝ) => Z s ^ j * Z (-s) ^ n + Z (-s) ^ j * Z s ^ n
    let G := fun (j : ℕ) (s : ℝ) => (k:ℂ)^j * (P (j+1) s * m j - P j s * m (j+1))
    have cp (j : ℕ) : Continuous (P j) := by unfold P Z; fun_prop
    have ip (j : ℕ) : IntegrableOn (P j) arc := (cp j).continuousOn.integrableOn_compact isCompact_Icc
    have cg (j : ℕ) : Continuous (G j) := by unfold G; fun_prop
    have pn (j : ℕ) (s : ℝ) : ‖P j s‖ ≤ 2 := by
      unfold P
      apply (norm_add_le _ _).trans
      simp [zn,norm_pow]; norm_num
    have gz (z : ℂ) (hz : ‖z‖ = 1) (he : series k m z = 0) :
        HasSum (fun j : ℕ => (k:ℂ)^j * (z^(j+1) * m j - z^j * m (j+1))) 0 := by
      have su : Summable (fun j : ℕ => (k:ℂ)^j * (z^(j+1) * m j - z^j * m (j+1))) := by
        apply Summable.of_norm_bounded ((summable_geometric_of_lt_one hk.le hk').mul_right (D*π+D*π))
        intro j
        rw [norm_mul, norm_pow, Complex.norm_real,Real.norm_of_nonneg hk.le]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply (norm_sub_le _ _).trans
        simpa [hz,norm_pow] using add_le_add (mb j) (mb (j+1))
      exact (mul_eq_zero.mp he |>.resolve_left cn) ▸ su.hasSum
    have lim (s : ℝ) (hs : s ∈ arc) : HasSum (fun j => G j s) 0 := by
      have hh := ((gz _ (zn s) (hv s hs).1).mul_right (Z (-s)^n)).add
        ((gz _ (zn (-s)) (hv s hs).2).mul_right (Z s^n))
      rw [zero_mul,zero_mul,zero_add] at hh
      refine hh.congr_fun ?_
      intro j
      unfold G P
      ring
    have hh : HasSum (fun j => ∫ s in arc, G j s) (∫ _s in arc, (0:ℂ)) := by
      apply hasSum_integral_of_dominated_convergence (F := G) (f := fun _ => 0)
        (fun j _ => k^j * (2*(D*π)+2*(D*π)))
      · exact fun j => (cg j).aestronglyMeasurable
      · intro j
        filter_upwards with s
        unfold G
        rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hk.le]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply (norm_sub_le _ _).trans
        simp only [norm_mul]
        exact add_le_add (mul_le_mul (pn _ _) (mb _) (norm_nonneg _) (by norm_num))
          (mul_le_mul (pn _ _) (mb _) (norm_nonneg _) (by norm_num))
      · exact Eventually.of_forall fun _ => (summable_geometric_of_lt_one hk.le hk').mul_right _
      · exact integrableOn_const (hs := measure_Icc_lt_top.ne)
      · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with s hs
        exact lim s hs
    rw [integral_zero] at hh
    refine hh.congr_fun ?_
    intro j
    unfold G
    rw [integral_const_mul, integral_sub ((ip _).mul_const _) ((ip _).mul_const _),
      integral_mul_const, integral_mul_const]
    unfold P
    rw [orth,orth]

  have recu (j : ℕ) : m j = (k:ℂ) * m (j+2) := by
    have hh := (coeff (j+1)).tsum_eq
    rw [tsum_eq_sum (s := {j,j+1})] at hh
    · rw [Finset.sum_pair (by omega)] at hh
      simp only [if_true, if_neg (show j ≠ j+1 by omega),if_neg (show j+1+1 ≠ j+1 by omega),
        zero_mul, sub_zero,zero_sub,pow_succ] at hh
      have ne : (k:ℂ)^j * (2 * (π:ℂ)) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hk.ne')) (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      apply mul_left_cancel₀ ne
      linear_combination hh
    · intro i hi
      simp at hi
      simp [hi.1,hi.2]
  intro r
  have rep (n : ℕ) : m r = (k:ℂ)^n * m (r+2*n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih, recu (r+2*n),pow_succ,show r+2*(n+1)=r+2*n+2 by omega,mul_assoc]
  have lt := (tendsto_pow_atTop_nhds_zero_of_lt_one hk.le hk').mul_const (D * π)
  rw [zero_mul] at lt
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto lt
  filter_upwards with n
  change ‖m r‖ ≤ _
  rw [rep n,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hk.le]
  exact mul_le_mul_of_nonneg_left (mb _) (by positivity)
