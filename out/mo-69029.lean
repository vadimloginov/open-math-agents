import OMAStatements.S_mo_69029
import Mathlib
-- ID: mo-69029
-- UTC: 2026-12-24T11:55:08Z
-- SHA: 6eda8dabcc53949e407b45de8afddff013385c7c
-- Model: GPT-6

open OMA.S_mo_69029 Finset Filter Topology
set_option maxHeartbeats 16000000 in
theorem OMA.solution : type_of% @OMA.S_mo_69029.main := by
  classical
  intro N G k f hf g
  let E := Fin N → ℝ
  let F : E → ℝ := fun x => f (G.mul g x)
  have hM : ContDiff ℝ (k+1) (fun p : E × E => G.mul p.1 p.2) :=
    G.contDiff_mul.of_le (by exact_mod_cast (show ((k+1 : ℕ) : ℕ∞) ≤ ⊤ from le_top))
  have hF : ContDiff ℝ (k+1) F :=
    hf.comp (hM.comp (contDiff_const.prodMk contDiff_id))
  let D := fun n => iteratedFDeriv ℝ n F 0
  let b : Fin N → E := fun i => Pi.single i 1
  -- Each choice of coordinates in the multilinear form contributes one weighted monomial.
  let d := fun (n : ℕ) (s : Fin n → Fin N) => ∑ i, G.w (s i)
  let c := fun (n : ℕ) (s : Fin n → Fin N) =>
    (n.factorial : ℝ)⁻¹ * D n (fun i => b (s i))
  let A := fun (n : ℕ) (s : Fin n → Fin N) (x : E) => c n s * ∏ i, x (s i)
  let P := fun (j : ℕ) (x : E) => ∑ n ∈ range (k+1),
    ∑ s : Fin n → Fin N, if d n s = j then A n s x else 0
  have ha (n : ℕ) (s : Fin n → Fin N) (r : ℝ) (x : E) :
      A n s (dil G.w r x) = r ^ d n s * A n s x := by
    simp only [A, dil, prod_mul_distrib, prod_pow_eq_pow_sum, d]
    ring
  have hex (n : ℕ) (x : E) :
      (n.factorial : ℝ)⁻¹ * D n (fun _ => x) = ∑ s : Fin n → Fin N, A n s x := by
    have hx : ∑ i, x i • b i = x := by
      ext i
      rw [show (∑ j, x j • b j) i = ∑ j, (x j • b j) i from Finset.sum_apply i _ (fun j => (x j • b j : Fin N → ℝ))]
      change ∑ j, (x j • (Pi.single j (1 : ℝ) : Fin N → ℝ)) i = x i
      simp [Pi.single_apply]
    have hm := (D n).map_sum (fun (_ : Fin n) (i : Fin N) => x i • b i)
    simp only [hx] at hm
    rw [hm, mul_sum]
    apply sum_congr rfl
    intro s _
    rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
    dsimp [A, c]
    ring
  have hp (j : ℕ) : IsHomogeneousPolynomial G j (P j) := by
    constructor
    · refine ⟨∑ n ∈ range (k+1), ∑ s : Fin n → Fin N, if d n s = j then
        MvPolynomial.C (c n s) * ∏ i, MvPolynomial.X (s i) else 0, ?_⟩
      intro x
      simp [P, A, apply_ite (MvPolynomial.eval x)]
    · intro r _ x
      simp only [P, mul_sum, ha]
      apply sum_congr rfl
      intro n _
      apply sum_congr rfl
      intro s _
      by_cases h : d n s = j <;> simp [h]
  have heuc (hw : ∀ i, G.w i = 1) (hm : ∀ x y, G.mul x y = x + y)
      (j : ℕ) (hj : j ≤ k) (x : E) :
      P j x = (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j f g (fun _ => x) := by
    unfold P
    rw [sum_eq_single_of_mem j (mem_range.mpr (by omega))]
    · simp only [d, hw, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one, ↓reduceIte]
      rw [← hex]
      simp only [D, F, hm, iteratedFDeriv_comp_add_left, add_zero]
    · intro n _ hn
      simp [d, hw, hn]
  -- Factor the dilation as e times a vector that varies smoothly even at zero.
  let z := fun (e : ℝ) (x : E) => dil (fun i => G.w i - 1) e x
  have hz (e : ℝ) (x : E) : e • z e x = dil G.w e x := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, z, dil, ← mul_assoc, ← pow_succ',
      Nat.sub_add_cancel (G.one_le_w i)]
  let T := fun (y : E) => ∑ n ∈ range (k+1), (n.factorial : ℝ)⁻¹ * D n (fun _ => y)
  have ht (e : ℝ) (he : 0 < e) (he1 : e ≤ 1) (x : E) :
      ∃ t ∈ Set.Icc (0 : ℝ) 1, F (dil G.w e x) - T (dil G.w e x) =
        iteratedFDeriv ℝ (k+1) F (t • z e x) (fun _ => z e x) * e^(k+1) /
          ((k+1).factorial : ℝ) := by
    let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight (z e x)
    have hL (a : ℝ) : L a = a • z e x := rfl
    have hfl : ContDiff ℝ (k+1) (F ∘ L) := hF.comp L.contDiff
    have hi (n : ℕ) (hn : n ≤ k+1) (a : ℝ) : iteratedDeriv n (F ∘ L) a =
        iteratedFDeriv ℝ n F (a • z e x) (fun _ => z e x) := by
      rw [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_right hF a
        (by exact_mod_cast hn : (n : WithTop ℕ∞) ≤ k+1)]
      simp [ContinuousMultilinearMap.compContinuousLinearMap_apply, hL]
    obtain ⟨t, hmem, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
      he.ne (n := k) hfl.contDiffOn
    rw [Set.uIoo_of_lt he] at hmem
    refine ⟨t, ⟨hmem.1.le, hmem.2.le.trans (by assumption)⟩, ?_⟩
    rw [hi _ le_rfl, sub_zero, Function.comp_apply, hL, hz] at h
    rw [← h, taylor_within_apply]
    congr 1
    apply sum_congr rfl
    intro n hn
    have hn' := (mem_range.mp hn).le
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc he.ne)
      (hfl.of_le (by exact_mod_cast hn')).contDiffAt Set.left_mem_uIcc, hi n hn',
      zero_smul, sub_zero, smul_eq_mul]
    have hsm := (D n).map_smul_univ (fun _ => e) (fun _ => z e x)
    simp only [hz, prod_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsm
    rw [hsm, mul_assoc]
  -- Collect terms above the cutoff after removing the common power of e.
  let R := fun (m : ℕ) (e : ℝ) (x : E) => ∑ n ∈ range (k+1), ∑ s : Fin n → Fin N,
    if d n s ≤ m then 0 else e^(d n s - (m+1)) * A n s x
  have splitT (m : ℕ) (e : ℝ) (x : E) :
      T (dil G.w e x) = (∑ j ∈ range (m+1), e^j * P j x) + e^(m+1) * R m e x := by
    simp only [T, hex, ha, P, R, mul_sum]
    rw [sum_comm (s := range (m+1)), ← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    rw [sum_comm (s := range (m+1)), ← sum_add_distrib]
    apply sum_congr rfl
    intro s _
    by_cases h : d n s ≤ m
    · simp [mul_ite, h]
    · simp [mul_ite, h, ← mul_assoc, ← pow_add,
        Nat.add_sub_of_le (show m+1 ≤ d n s by omega)]
  -- Bound the two remainders together on the product of two intervals and K.
  have est (m : ℕ) (hm : m ≤ k) (K : Set E) (hK : IsCompact K) :
      ∃ C : ℝ, 0 < C ∧ ∀ e : ℝ, 0 < e → e ≤ 1 → ∀ x ∈ K,
        |F (dil G.w e x) - ∑ j ∈ range (m+1), e^j * P j x| ≤ C * e^(m+1) := by
    let B := fun p : ℝ × ℝ × E =>
      iteratedFDeriv ℝ (k+1) F (p.1 • z p.2.1 p.2.2) (fun _ => z p.2.1 p.2.2) *
        p.2.1^(k-m) / ((k+1).factorial : ℝ) + R m p.2.1 p.2.2
    have hc : Continuous (fun p : ℝ × ℝ × E => z p.2.1 p.2.2) := by
      unfold z dil
      exact continuous_pi fun i => by fun_prop
    have hd := hF.continuous_iteratedFDeriv (m := k+1) (by simp)
    have hr : Continuous (fun p : ℝ × ℝ × E => R m p.2.1 p.2.2) := by
      apply continuous_finsetSum
      intro n _
      apply continuous_finsetSum
      intro s _
      by_cases h : d n s ≤ m
      · simp only [h, ↓reduceIte]
        exact continuous_const
      · simp only [h, ↓reduceIte, A]
        fun_prop
    have hb : Continuous B := by
      unfold B
      exact (((((hd.comp (continuous_fst.smul hc)).eval (continuous_pi fun _ => hc)).mul
        (continuous_snd.fst.pow _)).div_const _).add hr)
    have hI : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
    obtain ⟨C,hC⟩ := (hI.prod (hI.prod hK)).exists_bound_of_continuousOn hb.continuousOn
    refine ⟨|C|+1, by positivity, ?_⟩
    intro e he he1 x hx
    obtain ⟨t, hmem, h⟩ := ht e he he1 x
    have hb' := hC (t,e,x) ⟨hmem, ⟨he.le,he1⟩,hx⟩
    rw [Real.norm_eq_abs] at hb'
    rw [splitT m] at h
    have eq : F (dil G.w e x) - ∑ j ∈ range (m+1), e^j * P j x =
        B (t,e,x) * e^(m+1) := by
      dsimp only [B]
      rw [show e^(k+1) = e^(k-m) * e^(m+1) by rw [← pow_add]; congr 1; omega] at h
      linear_combination h
    rw [eq, abs_mul, abs_of_pos (pow_pos he _)]
    exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (by positivity)
  have dil0 (x : E) : dil G.w 0 x = 0 := by
    rw [← hz, zero_smul]
  have p0 (x : E) : P 0 x = f g := by
    have h := splitT 0 0 x
    simp only [dil0, zero_add, sum_range_one, pow_zero, one_mul, pow_one, zero_mul,
      add_zero] at h
    rw [← h]
    unfold T
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    · simp [D, iteratedFDeriv_zero_apply, F, G.mul_zero]
    · intro n _ hn
      rw [ContinuousMultilinearMap.map_coord_zero (D n) ⟨0, Nat.pos_of_ne_zero hn⟩ rfl,
        mul_zero]
  have unif (hk : 1 ≤ k) (K : Set E) (hK : IsCompact K) (η : ℝ) (hη : 0 < η) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 < e → e < δ → ∀ x ∈ K,
        |(F (dil G.w e x) - f g) / e - P 1 x| < η := by
    obtain ⟨C,hC,h⟩ := est 1 hk K hK
    refine ⟨min 1 (η/C), by positivity, ?_⟩
    intro e he heδ x hx
    have hu := h e he (lt_min_iff.mp heδ).1.le x hx
    simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, one_mul, p0, pow_one] at hu
    have heC := (lt_div_iff₀ hC).mp (lt_min_iff.mp heδ).2
    rw [div_sub' he.ne', abs_div, abs_of_pos he, div_lt_iff₀ he]
    rw [show F (dil G.w e x) - f g - e * P 1 x =
      F (dil G.w e x) - (f g + e * P 1 x) by ring]
    exact hu.trans_lt (by rw [pow_succ, pow_one, ← mul_assoc, mul_comm C]; exact mul_lt_mul_of_pos_right heC he)
  -- Take the limit for the constant coefficient, then divide by e and repeat.
  have uniq0 (n : ℕ) (a : ℕ → ℝ)
      (h : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 < e → e < δ →
        |∑ j ∈ range (n+1), e^j * a j| ≤ η * e^n) : a 0 = 0 := by
    let u := fun e : ℝ => ∑ j ∈ range (n+1), e^j * a j
    have hl : Tendsto u (𝓝[>] 0) (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro η hη
      obtain ⟨δ,hδ,hh⟩ := h (η/2) (by positivity)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ),
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with e he hed he1
      rw [Real.dist_eq, sub_zero]
      exact (hh e he hed).trans_lt ((mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (le_of_lt he) (le_of_lt he1))).trans_lt (by linarith))
    have hc : Continuous u := by unfold u; fun_prop
    have hh := tendsto_nhds_unique (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto) hl
    simpa [u, sum_range_succ', pow_succ] using hh
  have unique (n : ℕ) (a : ℕ → ℝ)
      (h : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 < e → e < δ →
        |∑ j ∈ range (n+1), e^j * a j| ≤ η * e^n) : ∀ j ≤ n, a j = 0 := by
    induction n generalizing a with
    | zero => intro j hj; simpa [Nat.eq_zero_of_le_zero hj] using uniq0 0 a h
    | succ n ih =>
      have h0 := uniq0 _ a h
      rintro (_|j) hj
      · exact h0
      apply ih (fun i => a (i+1)) _ j (by omega)
      intro η hη
      obtain ⟨δ,hδ,hh⟩ := h η hη
      refine ⟨δ,hδ,?_⟩
      intro e he hed
      have hh' := hh e he hed
      rw [sum_range_succ', h0, mul_zero, add_zero] at hh'
      simp only [pow_succ', mul_assoc, ← mul_sum, abs_mul, abs_of_pos he] at hh'
      apply le_of_mul_le_mul_left _ he
      rw [mul_left_comm e η]
      exact hh'
  refine ⟨P, hp, p0, ?_, ?_, ?_, heuc⟩
  · intro hk
    refine ⟨?_, unif hk⟩
    let H : E × E → ℝ := fun p => F (G.mul p.1 p.2)
    have hH : ContDiff ℝ (k+1) H := hF.comp hM
    let L := fderiv ℝ H (0,0)
    have path (x : E) : HasDerivAt (fun e => dil G.w e x) (z 0 x) 0 := by
      have hzc : ContDiff ℝ 1 (fun e : ℝ => z e x) := by
        unfold z dil
        apply contDiff_pi.mpr
        intro i
        fun_prop
      have hh := (hasDerivAt_id' (0 : ℝ)).smul
        ((hzc.differentiable one_ne_zero 0).hasDerivAt)
      rw [show (fun e : ℝ => dil G.w e x) = ((fun e : ℝ => e) • (fun e : ℝ => z e x)) from
        funext fun e => (hz e x).symm]
      simpa only [one_smul, zero_smul, zero_add] using hh
    -- Differentiate on the product group and restrict the linear map to each axis.
    have pair (x y : E) : P 1 (G.mul x y) = L (z 0 x, z 0 y) := by
      have hh : HasDerivAt (fun e => H (dil G.w e x, dil G.w e y))
          (L (z 0 x,z 0 y)) 0 := by
        have hD := (hH.differentiable (by simp) (dil G.w 0 x, dil G.w 0 y)).hasFDerivAt
        have h := hD.comp_hasDerivAt 0 ((path x).prodMk (path y))
        simp only [dil0] at h
        exact h
      have hl := (hasDerivAt_iff_tendsto_slope_zero.mp hh).mono_left
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 from nhdsGT_le_nhdsNE 0)
      apply tendsto_nhds_unique _ hl
      apply Metric.tendsto_nhds.mpr
      intro η hη
      obtain ⟨δ,hδ,hu⟩ := unif hk {G.mul x y} isCompact_singleton η hη
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with e he hed
      have h := hu e he hed _ (Set.mem_singleton _)
      rw [G.dil_mul e he, div_eq_inv_mul] at h
      simpa only [Real.dist_eq, zero_add, smul_eq_mul, dil0, H, F, G.mul_zero] using h
    intro x y
    have hx := pair x 0
    have hy := pair 0 y
    have hz0 : z 0 0 = 0 := by
      ext i
      change (0 : ℝ) ^ (G.w i - 1) * 0 = 0
      exact mul_zero _
    rw [G.mul_zero, hz0] at hx
    rw [G.zero_mul, hz0] at hy
    rw [pair, hx, hy, ← map_add]
    simp
  · intro K hK
    obtain ⟨C,_,h⟩ := est k le_rfl K hK
    exact ⟨C,h⟩
  · intro Q hQ j hj
    funext x
    apply sub_eq_zero.mp
    apply unique k (fun i => Q i x - P i x) _ j hj
    intro η hη
    obtain ⟨C,hC,h⟩ := est k le_rfl {x} isCompact_singleton
    obtain ⟨δ,hδ,hq⟩ := hQ x (η/2) (by positivity)
    refine ⟨min δ (min 1 (η/2/C)), by positivity, ?_⟩
    intro e he heδ
    obtain ⟨heδ',he'⟩ := lt_min_iff.mp heδ
    obtain ⟨he1,heC⟩ := lt_min_iff.mp he'
    have h1 := h e he he1.le x (Set.mem_singleton _)
    have h2 := hq e he heδ'
    have h3 : C * e^(k+1) ≤ η/2 * e^k := by
      rw [pow_succ', ← mul_assoc, mul_comm C]
      exact mul_le_mul_of_nonneg_right ((lt_div_iff₀ hC).mp heC).le (by positivity)
    simp only [mul_sub, sum_sub_distrib]
    apply abs_le.mpr
    change |F (dil G.w e x) - _| ≤ _ at h2
    constructor <;> linarith [(abs_le.mp (h1.trans h3)).1, (abs_le.mp (h1.trans h3)).2,
      (abs_le.mp h2).1, (abs_le.mp h2).2]

