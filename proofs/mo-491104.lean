import OMAStatements.S_mo_491104
import Mathlib
-- ID: mo-491104
-- UTC: 2026-12-22T11:33:20Z
-- SHA: 602190867029b16d1727b2390b2f76ab9e998508
-- Model: GPT-6
-- Dyadic affine families, normalized by a reflection in each direction.
-- Integrate the Cartesian product covers of transverse sections.
open MeasureTheory Set OMA.S_mo_491104
open scoped RealInnerProductSpace

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem OMA.solution : type_of% @OMA.S_mo_491104.main := by
  have step1 (n : ℕ) :
      ∃ (I : Type) (_ : Fintype I) (a b : I → ℝ),
        Fintype.card I = 2 ^ n ∧
        (∀ i, 0 ≤ a i ∧ a i ≤ 1) ∧
        (∀ i x, |a i * x + b i| ≤ |x| + 2) ∧
        (∀ x : ℝ, n + 1 ≤ x →
          (∀ i, 0 ≤ a i * x + b i ∧ a i * x + b i ≤ x - (x-n)*(1/2 : ℝ)^n) ∧
          ∀ i j, i ≠ j → (x-n)*(1/2 : ℝ)^n ≤ |(a i * x + b i) - (a j * x + b j)|) ∧
        (∀ x : ℝ, 0 ≤ x → x ≤ n →
          ∃ (J : Type) (_ : Fintype J) (c : J → ℝ) (r : ℝ),
            ((n:ℝ)-x)*(1/2 : ℝ)^n ≤ r ∧ Fintype.card J * r ≤ 3 ∧
            ∀ i, ∃ j, |(a i * x + b i) - c j| ≤ r) := by
    induction n with
    | zero =>
      refine ⟨Unit, inferInstance, fun _ => 0, fun _ => 0, by simp, by simp,
        fun i x => by simp; positivity, ?_, ?_⟩
      · intro x hx
        simp only [Nat.cast_zero] at hx
        exact ⟨fun i => by simp, fun i j h => (h (Subsingleton.elim i j)).elim⟩
      · intro x _ _
        exact ⟨Unit, inferInstance, fun _ => 0, 1, by simp; linarith, by simp, fun i => ⟨(), by simp⟩⟩
    | succ n ih =>
      obtain ⟨I, fi, a, b, card, slope, bound, sep, cov⟩ := ih
      let A : I ⊕ I → ℝ := Sum.elim (fun i => a i / 2) (fun i => (1 + a i) / 2)
      let B : I ⊕ I → ℝ := Sum.elim (fun i => (b i - a i) / 2) (fun i => (b i - a i) / 2)
      have L (i : I) (x : ℝ) :
          A (.inl i) * x + B (.inl i) = (a i * (x-1) + b i) / 2 := by
        simp [A,B]; ring
      have R (i : I) (x : ℝ) :
          A (.inr i) * x + B (.inr i) = (x + (a i * (x-1) + b i)) / 2 := by
        simp [A,B]; ring
      have bd (i : I ⊕ I) (x : ℝ) : |A i * x + B i| ≤ |x| + 2 := by
        have t := abs_sub (x) (1 : ℝ)
        rw [abs_one] at t
        have h := abs_le.mp (bound (Sum.elim id id i) (x-1))
        cases i with
        | inl i =>
          rw [L, abs_le]
          simp only [Sum.elim_inl, id_eq] at h
          constructor <;> linarith [abs_nonneg x]
        | inr i =>
          rw [R, abs_le]
          simp only [Sum.elim_inr, id_eq] at h
          constructor <;> linarith [le_abs_self x, neg_le_abs x]
      refine ⟨I ⊕ I, inferInstance, A, B, by rw [Fintype.card_sum, card, pow_succ]; omega,
        ?_, bd, ?_, ?_⟩
      · rintro (i|i) <;> simp only [A, Sum.elim_inl, Sum.elim_inr] <;>
          constructor <;> linarith [slope i]
      · intro x hx
        push_cast at hx
        obtain ⟨ran, gap⟩ := sep (x-1) (by linarith)
        have cross (i j : I) : (x-↑(n+1))*(1/2 : ℝ)^(n+1) ≤
            A (.inr i) * x + B (.inr i) - (A (.inl j) * x + B (.inl j)) := by
          rw [R,L,pow_succ]; push_cast
          linarith [ran i, ran j]
        constructor
        · rintro (i|i) <;> simp only [L,R,pow_succ,Nat.cast_succ] <;> constructor <;> linarith [ran i]
        · rintro (i|i) (j|j) hij
          · rw [L,L,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),pow_succ]
            push_cast; linarith [gap i j (fun e => hij (congrArg Sum.inl e))]
          · rw [abs_sub_comm]
            exact (cross j i).trans (le_abs_self _)
          · exact (cross i j).trans (le_abs_self _)
          · rw [R,R,← sub_div,add_sub_add_left_eq_sub,abs_div,
              abs_of_pos (by norm_num : (0:ℝ) < 2),pow_succ]
            push_cast; linarith [gap i j (fun e => hij (congrArg Sum.inr e))]
      · intro x hx hn
        by_cases h : x ≤ 1
        · refine ⟨Unit, inferInstance, fun _ => 0, 3, ?_, by simp, fun i => ⟨(), ?_⟩⟩
          · have p : (0:ℝ) < (2:ℝ)^(n+1) := by positivity
            rw [div_pow, one_pow, ← mul_div_assoc, div_le_iff₀ p]
            have hn' : (n:ℝ)+1 ≤ (2:ℝ)^(n+1) := by
              have hh := one_add_mul_le_pow (show (-2:ℝ) ≤ 1 by norm_num) (n+1)
              norm_num at hh
              linarith
            push_cast; linarith
          · rw [sub_zero]
            exact (bd i x).trans (by rw [abs_of_nonneg hx]; linarith)
        · push_cast at hn
          obtain ⟨J, fj, c, r, hr, sz, cover⟩ := cov (x-1) (by linarith) (by linarith)
          refine ⟨J ⊕ J, inferInstance, Sum.elim (fun j => c j / 2) (fun j => (x+c j)/2),
            r/2, by rw [pow_succ]; push_cast; linarith, ?_, ?_⟩
          · rw [Fintype.card_sum, Nat.cast_add]
            linarith
          · rintro (i|i) <;> obtain ⟨j,hj⟩ := cover i
            · refine ⟨.inl j, ?_⟩
              rw [L,Sum.elim_inl,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
              linarith
            · refine ⟨.inr j, ?_⟩
              rw [R,Sum.elim_inr,← sub_div,add_sub_add_left_eq_sub,abs_div,
                abs_of_pos (by norm_num : (0:ℝ) < 2)]
              linarith

  have step2 (d : ℕ) (D : ℝ) (hd : D = d+1)
      (a b : Fin d → ℝ) (ha : ∀ i, |a i| * D ≤ 1/10) :
      ∃ f : Space (d+1) ≃ᵢ Space (d+1), MeasurePreserving f ∧
        ∀ δ : ℝ, 0 < δ → ∀ z : Space (d+1), 0 ≤ z 0 → z 0 ≤ 3 →
          (∀ i : Fin d, |z i.succ| ≤ δ) →
          (0.9 * z 0 - D*δ ≤ f z 0 ∧ f z 0 ≤ z 0 + D*δ) ∧
          ∀ i : Fin d, |f z i.succ - (a i * f z 0 + b i)| ≤ 2*D*δ := by
    have hD : 1 ≤ D := by rw [hd]; simp
    have aux (w : Space (d+1)) (r : ℝ) (hr : 0 ≤ r)
        (hw : ∀ i, |w i| ≤ r) : ‖w‖ ≤ D*r := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
      refine ⟨mul_nonneg (by linarith) hr, ?_⟩
      calc
        _ ≤ ∑ _ : Fin (d+1), r^2 := Finset.sum_le_sum fun i _ => by
          rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hw i) _
        _ = D*r^2 := by simp [hd]
        _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    let e : Space (d+1) := EuclideanSpace.single 0 1
    let w : Space (d+1) := WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) 0 a)
    have e0 : e 0 = 1 := by simp [e]
    have es (i : Fin d) : e i.succ = 0 := by simp [e]
    have w0 : w 0 = 0 := by simp [w]
    have ws (i : Fin d) : w i.succ = a i := by simp [w]
    have he : ‖e‖ = 1 := by simp [e]
    have hw : ‖w‖ ≤ 1/10 := by
      have dp : 0 < D := by linarith
      refine (aux w (1/10/D) (by positivity) ?_).trans (by field_simp; exact le_rfl)
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [w0, abs_zero]; positivity
      · rw [ws, le_div_iff₀ dp]; exact ha j
    let q := e + w
    have q0 : q 0 = 1 := by simp [q,e0,w0]
    have qs (i : Fin d) : q i.succ = a i := by simp [q,es,ws]
    have lo : 1 ≤ ‖q‖ := by simpa [q0] using PiLp.norm_apply_le q 0
    have hi : ‖q‖ ≤ 1.1 := (norm_add_le e w).trans (by linarith)
    have qp : 0 < ‖q‖ := by linarith
    let v := ‖q‖⁻¹ • q
    have hv : ‖e‖ = ‖v‖ := by
      rw [he, show v = _ from rfl, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ qp.ne']
    let T := (ℝ ∙ (e-v))ᗮ.reflection
    have hT : T e = v := Submodule.reflection_sub hv
    let u : Space (d+1) := WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) 0 b)
    have u0 : u 0 = 0 := by simp [u]
    have us (i : Fin d) : u i.succ = b i := by simp [u]
    refine ⟨T.toIsometryEquiv.trans (IsometryEquiv.addRight u),
      (measurePreserving_add_right volume u).comp T.measurePreserving, ?_⟩
    intro δ hδ z hz _ h
    let y := T (z - z 0 • e)
    have hy : ‖y‖ ≤ D*δ := by
      rw [show y = T _ from rfl, T.norm_map]
      refine aux _ _ hδ.le ?_
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [e0] using hδ.le
      · simpa [es] using h j
    have by' (i : Fin (d+1)) : |y i| ≤ D*δ := by
      rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le y i).trans hy
    have E : T z = y + z 0 • v := by simp [y, hT]
    change (0.9 * z 0 - D*δ ≤ (T z + u) 0 ∧ (T z + u) 0 ≤ z 0 + D*δ) ∧
      ∀ i : Fin d, |(T z + u) i.succ - (a i * (T z + u) 0 + b i)| ≤ 2*D*δ
    rw [E]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v, q0, qs, u0, us, mul_one, add_zero]
    constructor
    · have l : 0.9 ≤ ‖q‖⁻¹ := by rw [le_inv_comm₀ (by norm_num) qp]; norm_num; linarith
      have r : ‖q‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ lo
      constructor <;> nlinarith [abs_le.mp (by' 0)]
    · intro i
      have ai : |a i| ≤ 1 := by nlinarith [ha i, abs_nonneg (a i)]
      have m := mul_le_mul ai (by' 0) (abs_nonneg _) (by norm_num)
      rw [← abs_mul, one_mul] at m
      rw [abs_le]
      constructor <;> linarith [abs_le.mp m, abs_le.mp (by' i.succ)]

  have step3 (d : ℕ) (hd : 2 ≤ d+1) (δ : ℝ) (hδ : 0 < δ)
      (I : Type) [Fintype I] (f : I → Space (d+1) ≃ᵢ Space (d+1))
      (hf : ∀ i, MeasurePreserving (f i)) (K : ℝ) (hk : 0 ≤ K)
      (hc : ∀ x : ℝ, (∃ i, ∃ z ∈ tubeSet hd δ (f i), z 0 = x) →
        x ∈ Icc (-1 : ℝ) 2 ∧
        ∃ (J : Type) (_ : Fintype J) (c : J → ℝ) (r : ℝ),
          0 ≤ r ∧ Fintype.card J * (2*r) ≤ K ∧
          ∀ i, ∀ z ∈ tubeSet hd δ (f i), z 0 = x →
            ∀ k : Fin d, ∃ j, |z k.succ - c j| ≤ r) :
      (∀ i, volume (tubeSet hd δ (f i)) = ENNReal.ofReal (δ^d)) ∧
      volume (⋃ i, tubeSet hd δ (f i)) ≤ ENNReal.ofReal (3*K^d) := by
    let E : (ℝ × (Fin d → ℝ)) ≃ᵐ Space (d+1) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0).symm.trans
        (MeasurableEquiv.toLp 2 (Fin (d+1) → ℝ))
    have mp : MeasurePreserving E := (PiLp.volume_preserving_toLp (Fin (d+1))).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0).symm
    have E0 (x : ℝ) (y : Fin d → ℝ) : E (x,y) 0 = x := by
      simp [E, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    have Es (x : ℝ) (y : Fin d → ℝ) (k : Fin d) : E (x,y) k.succ = y k := by
      simp [E, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    have base : E ⁻¹' baseTube (d+1) hd δ =
        Icc (0:ℝ) 1 ×ˢ univ.pi (fun _ : Fin d => Icc (0:ℝ) δ) := by
      ext ⟨x,y⟩
      change (E (x,y) 0 ∈ Icc (0:ℝ) 1 ∧ _) ↔ _
      rw [E0]
      constructor
      · exact fun h => ⟨h.1, fun k _ => by change y k ∈ Icc (0:ℝ) δ; rw [← Es x y k]; exact h.2 k.succ (by simp)⟩
      · rintro ⟨h,h'⟩
        refine ⟨h, ?_⟩
        intro j
        refine Fin.cases ?_ (fun k _ => ?_) j
        · simp
        · rw [Es]; exact h' k (mem_univ k)
    have mb : MeasurableSet (baseTube (d+1) hd δ) := by
      have h : MeasurableSet (E ⁻¹' baseTube (d+1) hd δ) → MeasurableSet (baseTube (d+1) hd δ) := fun h => by simpa [preimage_preimage] using E.symm.measurable h
      apply h
      rw [base]
      exact measurableSet_Icc.prod (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
    have emb (i : I) := (f i).toHomeomorph.measurableEmbedding
    constructor
    · intro i
      unfold tubeSet
      rw [← (hf i).measure_preimage_emb (emb i), Set.preimage_image_eq _ (f i).injective,
        ← mp.measure_preimage_emb E.measurableEmbedding, base, Measure.volume_eq_prod,
        Measure.prod_prod, volume_pi_pi]
      simp [Real.volume_Icc, ENNReal.ofReal_pow hδ.le]
    let S := ⋃ i, tubeSet hd δ (f i)
    have ms : MeasurableSet S := MeasurableSet.iUnion fun i => (emb i).measurableSet_image' mb
    change volume S ≤ _
    rw [← mp.measure_preimage_emb E.measurableEmbedding, Measure.volume_eq_prod,
      Measure.prod_apply (mp.measurable ms)]
    calc
      _ ≤ ∫⁻ x : ℝ, (Icc (-1 : ℝ) 2).indicator (fun _ => ENNReal.ofReal (K^d)) x := by
        apply lintegral_mono
        intro x
        by_cases h : ∃ i, ∃ z ∈ tubeSet hd δ (f i), z 0 = x
        · obtain ⟨hx,J,fj,c,r,hr,sz,cov⟩ := hc x h
          rw [indicator_of_mem hx]
          let U := ⋃ j, Icc (c j - r) (c j + r)
          have hu : volume U ≤ ENNReal.ofReal K := by
            refine (measure_iUnion_le _).trans ?_
            simp only [Real.volume_Icc, show ∀ a : ℝ, a+r-(a-r) = 2*r from fun a => by ring,
              tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal sz
          refine (measure_mono (t := univ.pi fun _ : Fin d => U) ?_).trans ?_
          · intro y hy k _
            obtain ⟨i,hi⟩ := mem_iUnion.mp (show E (x,y) ∈ S from hy)
            obtain ⟨j,hj⟩ := cov i _ hi (E0 x y) k
            rw [Es, abs_le] at hj
            exact mem_iUnion.mpr ⟨j, by constructor <;> linarith⟩
          · rw [volume_pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ENNReal.ofReal_pow hk]
            exact pow_le_pow_left' hu _
        · have empty : Prod.mk x ⁻¹' (E ⁻¹' S) = ∅ := by
            apply eq_empty_of_forall_notMem
            intro y hy
            obtain ⟨i,hi⟩ := mem_iUnion.mp (show E (x,y) ∈ S from hy)
            exact h ⟨i, _, hi, E0 x y⟩
          simp only [empty, measure_empty]; exact zero_le
      _ = _ := by
        rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
          ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3)]
        norm_num [mul_comm]

  have step4 (d : ℕ) (hd : 2 ≤ d+1) (D s δ : ℝ) (hD : D = d+1)
      (hs : 0 < s) (hS : s*D ≤ 1/10) (hδ : 0 < δ)
      (n : ℕ) (hn : 5 ≤ (n:ℝ)) (small : D*δ ≤ s*(1/2:ℝ)^n/100) :
      ∃ (m : ℕ) (f : Fin m → (Space (d+1) ≃ᵢ Space (d+1))),
        m = (2^n)^d ∧
        (∀ i j : Fin m, i ≠ j →
          Disjoint (shiftedTubeSet hd δ (f i)) (shiftedTubeSet hd δ (f j))) ∧
        (∀ i, volume (tubeSet hd δ (f i)) = ENNReal.ofReal (δ^d)) ∧
        volume (⋃ i, tubeSet hd δ (f i)) ≤ ENNReal.ofReal (3*(18*s/n)^d) := by
    obtain ⟨I,fi,a,b,card,slope,_,sep,cov⟩ := step1 n
    have D1 : 1 ≤ D := by rw [hD]; simp
    have Dp : 0 < D := by linarith
    have np : 0 < (n:ℝ) := by linarith
    have s1 : s ≤ 1/10 := by nlinarith
    have sm : D*δ ≤ 0.01 := by
      have hh : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    let q := 1.5*s/n
    have qp : 0 < q := by unfold q; positivity
    have qn : q*n = 1.5*s := div_mul_cancel₀ _ np.ne'
    let t (x : ℝ) := (x+0.1)*n/1.5
    let m := (2^n)^d
    let e : Fin m ≃ (Fin d → I) :=
      (Fintype.equivFinOfCardEq (by simp [card, m])).symm
    let A (i : Fin m) (k : Fin d) := s * a (e i k)
    let B (i : Fin m) (k : Fin d) := 0.1*A i k + q * b (e i k)
    have hA (i : Fin m) (k : Fin d) : |A i k| * D ≤ 1/10 := by
      rw [abs_of_nonneg (show 0 ≤ A i k from mul_nonneg hs.le (slope _).1)]
      exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hs.le (slope _).2) Dp.le).trans hS
    choose f mp ctrl using fun i => step2 d D hD (A i) (B i) (hA i)
    have eq (i : Fin m) (k : Fin d) (x : ℝ) :
        A i k * x + B i k = q * (a (e i k) * t x + b (e i k)) := by
      unfold B A t
      linear_combination -(a (e i k)*(x+0.1)/1.5) * qn
    have coord (z : Space (d+1)) (h : ∀ j : Fin (d+1), j.val ≠ 0 → z j ∈ Icc (0:ℝ) δ)
        (k : Fin d) : |z k.succ| ≤ δ := by
      obtain ⟨l,r⟩ := h k.succ (by simp)
      rwa [abs_of_nonneg l]
    refine ⟨m, f, rfl, ?_, step3 d hd δ hδ (Fin m) f mp _ (by positivity) ?_⟩
    · intro i j hij
      obtain ⟨k, hk⟩ := Function.ne_iff.mp (e.injective.ne hij)
      rw [Set.disjoint_left]
      rintro z ⟨u,hu,eu⟩ ⟨v,hv,ev⟩
      change u 0 ∈ Icc (2:ℝ) 3 ∧ _ at hu
      change v 0 ∈ Icc (2:ℝ) 3 ∧ _ at hv
      have cu := ctrl i δ hδ u (by linarith [hu.1.1]) hu.1.2 (coord u hu.2)
      have cv := ctrl j δ hδ v (by linarith [hv.1.1]) hv.1.2 (coord v hv.2)
      rw [eu] at cu
      rw [ev] at cv
      have hx : 1.7 ≤ z 0 := by linarith [cu.1.1,hu.1.1]
      have ht : 1.2*n ≤ t (z 0) := by unfold t; rw [le_div_iff₀ (by norm_num)]; linarith only [mul_le_mul_of_nonneg_right hx np.le]
      have gap := (sep (t (z 0)) (by linarith)).2 _ _ hk
      have lower := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right (show 0.2*n ≤ t (z 0) - n by linarith)
          (show 0 ≤ (1/2:ℝ)^n by positivity)).trans gap) qp.le
      rw [← abs_of_pos qp, ← abs_mul, mul_sub, ← eq, ← eq, abs_of_pos qp] at lower
      have up : |A i k * z 0 + B i k - (A j k * z 0 + B j k)| ≤ 4*D*δ := by
        rw [abs_le]
        constructor <;> linarith [abs_le.mp (cu.2 k), abs_le.mp (cv.2 k)]
      have low : 0.3*s*(1/2:ℝ)^n ≤ 4*D*δ := by
        apply le_trans _ (lower.trans up)
        linear_combination -0.2*(1/2:ℝ)^n * qn
      nlinarith [mul_pos hs (show 0 < (1/2:ℝ)^n by positivity)]
    · rintro x ⟨i,_,⟨u,hu,rfl⟩,ex⟩
      change u 0 ∈ Icc (0:ℝ) 1 ∧ _ at hu
      have cu := ctrl i δ hδ u hu.1.1 (by linarith [hu.1.2]) (coord u hu.2)
      have xl : -0.1 ≤ x := by linarith [cu.1.1,hu.1.1]
      have xr : x ≤ 1.1 := by linarith [cu.1.2,hu.1.2]
      have tl : 0 ≤ t x := by unfold t; exact div_nonneg (mul_nonneg (by linarith) np.le) (by norm_num)
      have tr : t x ≤ 0.8*n := by unfold t; rw [div_le_iff₀ (by norm_num)]; linarith only [mul_le_mul_of_nonneg_right xr np.le]
      obtain ⟨J,fj,c,r,hr,sz,cover⟩ := cov (t x) tl (by linarith)
      have rr : 2*D*δ ≤ q*r := by
        have hh := mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right (show 0.2*n ≤ (n:ℝ)-t x by linarith)
            (show 0 ≤ (1/2:ℝ)^n by positivity)).trans hr) qp.le
        have low : 0.3*s*(1/2:ℝ)^n ≤ q*r := by
          apply le_trans _ hh
          linear_combination -0.2*(1/2:ℝ)^n * qn
        linarith [mul_pos hs (show 0 < (1/2:ℝ)^n by positivity)]
      refine ⟨⟨by linarith, by linarith⟩,J,fj,fun j => q*c j,2*(q*r),
        by nlinarith [mul_pos Dp hδ], ?_, ?_⟩
      · have h := mul_le_mul_of_nonneg_left sz qp.le
        change _ ≤ 18*s/n
        calc
          _ ≤ 12*q := by linarith
          _ = _ := by unfold q; ring
      · rintro j _ ⟨v,hv,rfl⟩ ex' k
        change v 0 ∈ Icc (0:ℝ) 1 ∧ _ at hv
        have cv := (ctrl j δ hδ v hv.1.1 (by linarith [hv.1.2]) (coord v hv.2)).2 k
        rw [ex', eq] at cv
        obtain ⟨l,hl⟩ := cover (e j k)
        have hh := mul_le_mul_of_nonneg_left hl qp.le
        refine ⟨l, ?_⟩
        rw [abs_le]
        constructor <;> linarith [abs_le.mp cv, mul_le_mul_of_nonneg_left (abs_le.mp hl).1 qp.le,
          mul_le_mul_of_nonneg_left (abs_le.mp hl).2 qp.le]

  rintro (_|d) hd
  · omega
  let D : ℝ := d+1
  have D1 : 1 ≤ D := by simp [D]
  have dp : 0 < D := by linarith
  let s : ℝ := 1/(10*D)
  have sp : 0 < s := by unfold s; positivity
  have ss : s*D ≤ 1/10 := by unfold s; field_simp; exact le_rfl
  let H := 100*D/s
  have hp : 0 < H := by unfold H; positivity
  have he : H*s = 100*D := div_mul_cancel₀ _ sp.ne'
  have h1 : 1 ≤ H := by
    apply le_of_mul_le_mul_right _ sp
    nlinarith
  let C := 36*s*H*(H+2)
  have cp : 0 < C := by unfold C; positivity
  refine ⟨3*C^d, 1/(64*H), by positivity, by positivity, ?_⟩
  intro δ hδ hsmall
  have h64 : 64 < 1/(H*δ) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith only [(lt_div_iff₀ (by positivity : 0 < 64*H)).mp hsmall]
  obtain ⟨n,lo,hi⟩ := exists_nat_pow_near (by linarith : 1 ≤ 1/(H*δ)) (by norm_num : (1:ℝ) < 2)
  have hn : 5 ≤ n := by
    by_contra! h
    have hu := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show n+1 ≤ 5 by omega)
    linarith
  have nr : 5 ≤ (n:ℝ) := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith
  have small : D * δ ≤ s*(1/2:ℝ)^n/100 := by
    rw [div_pow, one_pow, ← mul_div_assoc, mul_one, le_div_iff₀ (by norm_num),
      le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at lo
    linear_combination s * lo - δ * (2:ℝ)^n * he
  obtain ⟨m,f,hm,disj,v,u⟩ := step4 d hd D s δ rfl sp ss hδ n nr small
  refine ⟨m,f,by rw [hm]; positivity,disj,?_⟩
  have hδ1 : δ < 1 := hsmall.trans_le (by rw [div_le_iff₀ (by positivity)]; linarith)
  have lp : 0 < Real.log (1/δ) := Real.log_pos (by rwa [one_div, one_lt_inv₀ hδ])
  have hh : 1/δ < H*2^(n+1) := by
    rw [div_lt_iff₀ hδ]
    linarith only [(div_lt_iff₀ (by positivity : 0 < H*δ)).mp hi]
  have l : Real.log (1/δ) ≤ (H+2)*n := by
    have h := Real.log_le_log (by positivity) hh.le
    rw [Real.log_mul hp.ne' (by positivity), Real.log_pow, Nat.cast_add, Nat.cast_one] at h
    nlinarith [Real.log_le_sub_one_of_pos hp, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have k : 18*s/n ≤ C/Real.log (1/δ) * (2^n*δ) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ np lp]
    unfold C
    have g : 1 ≤ 2*H*2^n*δ := by
      rw [pow_succ, div_lt_iff₀ hδ] at hh
      linarith
    have g' := mul_le_mul_of_nonneg_left g
      (show 0 ≤ 18*s*(H+2)*n by positivity)
    linarith only [g', mul_le_mul_of_nonneg_left l (show 0 ≤ 18*s by positivity)]
  simp only [Nat.succ_sub_one, v, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, hm]
  apply le_trans u
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  push_cast
  calc
    _ ≤ 3*(C/Real.log (1/δ) * (2^n*δ))^d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) k _) (by norm_num)
    _ = _ := by rw [mul_pow,div_pow,mul_pow]; ring
