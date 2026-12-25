import OMAStatements.S_arxiv_1804_09702
import Mathlib
-- ID: arxiv-1804.09702
-- UTC: 2026-12-25T08:19:19Z
-- SHA: 458f55e1e07d622be0e669e541ecb64a416ee504
-- Model: GPT-6
-- The series converges (1), and (2) reduces the limit to a pair estimate.
-- Lemmas 3–8 prove real mode bounds, including the translated diagonal.
-- Missing: factor the complex coefficients out of the real inner product,
-- combine the four shifted products from (7), and match the normalization
-- and diagonal constant in (2) using the scales from (8).

open Finset

theorem OMA.partial_1 (n : ℕ) (hn : 3 ≤ n) (a : ℕ → ℂ)
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, ∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2 ≤ C * (M : ℝ)) :
    Summable (fun m : ℕ => ‖a (m + 1)‖ ^ 2 / ((m + 1 : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ)))) := by
  obtain ⟨C,hC,H⟩ := h
  let p : ℝ := 1 + 1 / (n : ℝ)
  have hp : 1 < p := by unfold p; exact lt_add_of_pos_right _ (by positivity)
  let w (k : ℕ) := 1 / ((k : ℝ) + 1) ^ p
  have hw (k : ℕ) : 0 ≤ w k := by unfold w; positivity
  have hd (k : ℕ) : w (k+1) ≤ w k := by
    apply one_div_le_one_div_of_le (by positivity)
    apply Real.rpow_le_rpow (by positivity) _ (by linarith)
    push_cast
    linarith
  have hs : Summable w := by
     have ha (m : ℕ) : |(m : ℝ) + 1| = (m : ℝ) + 1 := abs_of_nonneg (by positivity)
     simpa only [w, ha] using
      (Real.summable_one_div_nat_add_rpow 1 p).mpr hp
  let D (k : ℕ) := C * (k : ℝ) - ∑ m ∈ Icc 1 k, ‖a m‖ ^ 2
  have hD (k : ℕ) : 0 ≤ D k := sub_nonneg.mpr (H k)
  have bound (k : ℕ) :
      ∑ m ∈ range k, ‖a (m+1)‖ ^ 2 * w m + D k * w k ≤ C * ∑ m ∈ range k, w m := by
    induction k with
    | zero => simp [D]
    | succ k ih =>
      have step : D (k+1) = D k + C - ‖a (k+1)‖ ^ 2 := by
        unfold D
        rw [sum_Icc_succ_top (by omega : 1 ≤ k+1)]
        push_cast
        ring
      rw [sum_range_succ, sum_range_succ]
      have e := mul_le_mul_of_nonneg_left (hd k) (hD (k+1))
      rw [step] at e ⊢
      linarith
  refine summable_of_sum_range_le (c := C * ∑' k, w k) (fun k => by positivity) ?_
  intro k
  have b := (le_add_of_nonneg_right (mul_nonneg (hD k) (hw k))).trans (bound k)
  have t := b.trans (mul_le_mul_of_nonneg_left (hs.sum_le_tsum (range k) (fun i _ => hw i)) hC)
  simpa [w, p, div_eq_mul_inv] using t

open Filter OMA.S_arxiv_1804_09702
open scoped Topology RealInnerProductSpace

-- Reduction to a uniform two-frequency estimate. F is the increment
-- when the truncation is increased from i to i+1, counting from zero.
set_option maxHeartbeats 1500000 in
theorem OMA.partial_2 (n : ℕ) (hn : 3 ≤ n) (a : ℕ → ℂ)
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, ∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2 ≤ C * (M : ℝ))
    (ε θ : ℝ) (ht : 0 < θ) (hte : θ < ε) (Δ : ℝ → ℝ) :
    let b := fun i : ℕ => ‖a (i+1)‖ ^ 2 / ((i+1 : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ)))
    let c := (1 / Real.pi ^ 2) * (((2 : ℝ) ^ ((2 : ℝ) - 1 / (n : ℝ)) - 1) / (2 * (n : ℝ) - 1))
    let P := fun (X : ℝ) (M : ℕ) (x : ℝ) => voronoiMain n a M (x + Δ X) - voronoiMain n a M x
    let F := fun (X : ℝ) (i : ℕ) (x : ℝ) => P X (i+1) x - P X i x
    let d := fun X : ℝ => (1 / X) / X ^ ((1 : ℝ) - 1 / (n : ℝ))
    (∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ X : ℝ in atTop, ∀ i ∈ range ⌊X ^ θ⌋₊, ∀ j ∈ range ⌊X ^ θ⌋₊,
      |d X * (∫ x in X..(2*X), ⟪F X i x, F X j x⟫) - (if i = j then c * b i else 0)| ≤
        K * X ^ (-ε) * (b i + b j)) →
    Tendsto (fun X : ℝ => ((1 / X) * ∫ x in X..(2*X), ‖P X ⌊X ^ θ⌋₊ x‖ ^ 2) /
      X ^ ((1 : ℝ) - 1 / (n : ℝ))) atTop (𝓝 (meanSquareConst n a)) := by
  intro b c P F d hp
  obtain ⟨K,hK,H⟩ := hp
  let M := fun X : ℝ => ⌊X ^ θ⌋₊
  let S := fun X : ℝ => ∑ i ∈ range (M X), b i
  let T := ∑' i, b i
  have hb (i : ℕ) : 0 ≤ b i := by unfold b; positivity
  have hs : Summable b := OMA.partial_1 n hn a h
  have hS : Tendsto S atTop (𝓝 T) :=
    hs.hasSum.tendsto_sum_nat.comp (tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop ht))
  have hlim : Tendsto (fun X : ℝ => K * X ^ (-(ε-θ)) * (2*T)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (sub_pos.mpr hte)).const_mul K).mul_const (2*T)
  have hc : ∀ M, Continuous (voronoiMain n a M) := by
    intro m
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have he : 0 ≤ (1 : ℝ)/2 - 1/(2*(n : ℝ)) := by
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    unfold voronoiMain
    fun_prop (disch := first | positivity | exact Or.inr he | right; positivity)
  have hf (X : ℝ) (i : ℕ) : Continuous (F X i) := by
    unfold F P
    fun_prop
  have heq (X : ℝ) (m : ℕ) (x : ℝ) :
      ‖P X m x‖ ^ 2 = ∑ i ∈ range m, ∑ j ∈ range m, ⟪F X i x, F X j x⟫ := by
    have hp' : P X m x = ∑ i ∈ range m, F X i x := by
      unfold F
      rw [sum_range_sub (fun i => P X i x)]
      simp [P, voronoiMain]
    rw [hp', ← real_inner_self_eq_norm_sq, sum_inner]
    simp only [inner_sum]
  have hmain := (hS.const_mul c)
  change Tendsto _ atTop (𝓝 (c * T))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero, add_zero] using hmain.sub hlim) (by simpa only [sub_zero, add_zero] using hmain.add hlim) ?_ ?_ <;>
    filter_upwards [H, eventually_gt_atTop (0 : ℝ)] with X hx hX
  all_goals
    have hi (i j : ℕ) : IntervalIntegrable (fun x => ⟪F X i x, F X j x⟫) MeasureTheory.volume X (2*X) :=
      ((hf X i).inner (hf X j)).intervalIntegrable _ _
    let r := range (M X)
    have hbound :
        |((1 / X) * ∫ x in X..(2*X), ‖P X (M X) x‖ ^ 2) / X ^ ((1 : ℝ) - 1 / (n : ℝ)) -
          c * S X| ≤ K * X ^ (-(ε-θ)) * (2*T) := by
      simp_rw [heq]
      have hrow (i : ℕ) : IntervalIntegrable (fun x => ∑ j ∈ range (M X), ⟪F X i x, F X j x⟫) MeasureTheory.volume X (2*X) := by
        apply Continuous.intervalIntegrable
        exact continuous_finsetSum _ (fun j _ => (hf X i).inner (hf X j))
      rw [intervalIntegral.integral_finsetSum (fun i _ => hrow i)]
      have row (i : ℕ) := intervalIntegral.integral_finsetSum (s := range (M X)) (fun j _ => hi i j)
      simp_rw [row]
      rw [mul_div_right_comm, Finset.mul_sum, show c * S X =
        ∑ i ∈ r, ∑ j ∈ r, if i = j then c * b i else 0 by
          unfold S
          rw [Finset.mul_sum]
          exact sum_congr rfl fun i hi' => by simp [hi']]
      unfold r
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_sum (fun i hi' => (abs_sum_le_sum_abs _ _).trans
        (sum_le_sum (fun j hj => hx i hi' j hj)))).trans ?_
      simp only [← Finset.mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      have hST : S X ≤ T := hs.sum_le_tsum _ (fun i _ => hb i)
      have hM : (M X : ℝ) ≤ X ^ θ := Nat.floor_le (by positivity)
      rw [show -(ε-θ) = -ε + θ by ring, Real.rpow_add hX]
      change K * X ^ (-ε) * ((M X : ℝ) * S X + (M X : ℝ) * S X) ≤ _
      have h0 : 0 ≤ S X := sum_nonneg fun i _ => hb i
      calc
        _ ≤ K * X ^ (-ε) * (X ^ θ * T + X ^ θ * T) := by gcongr
        _ = _ := by ring
    unfold M at hbound
    linarith only [(abs_le.mp hbound).1, (abs_le.mp hbound).2]

-- A first derivative estimate for the cosine integrals in the reduction.
-- Relative curvature allows the same bound for small frequency gaps.
open scoped Interval
set_option maxHeartbeats 1000000 in
theorem OMA.partial_3 (X A c : ℝ) (hX : 0 < X) (hA : 0 ≤ A) (hc : 0 < c)
    (w w' φ p q : ℝ → ℝ)
    (hw : ∀ x ∈ Set.Icc X (2*X), HasDerivAt w (w' x) x)
    (hφ : ∀ x ∈ Set.Icc X (2*X), HasDerivAt φ (p x) x)
    (hp : ∀ x ∈ Set.Icc X (2*X), HasDerivAt p (q x) x)
    (hw' : ContinuousOn w' (Set.Icc X (2*X)))
    (hq : ContinuousOn q (Set.Icc X (2*X)))
    (bound : ∀ x ∈ Set.Icc X (2*X), |w x| ≤ A ∧ |w' x| ≤ A/X ∧
      c ≤ |p x| ∧ |q x| ≤ 4 * |p x| / X) :
    |∫ x in X..(2*X), w x * Real.cos (φ x)| ≤ 7 * A / c := by
  have hle : X ≤ 2*X := by linarith
  have ne (x) (hx : x ∈ Set.Icc X (2*X)) : p x ≠ 0 :=
    abs_pos.mp (hc.trans_le (bound x hx).2.2.1)
  let u := fun x => w x / p x
  let v := fun x => Real.sin (φ x)
  let U := fun x => (w' x * p x - w x * q x) / p x ^ 2
  let V := fun x => Real.cos (φ x) * p x
  have du : ∀ x ∈ [[X,2*X]], HasDerivAt u (U x) x := by
    rw [Set.uIcc_of_le hle]
    exact fun x hx => (hw x hx).div (hp x hx) (ne x hx)
  have dv : ∀ x ∈ [[X,2*X]], HasDerivAt v (V x) x := by
    rw [Set.uIcc_of_le hle]
    exact fun x hx => (hφ x hx).sin
  have cw : ContinuousOn w (Set.Icc X (2*X)) :=
    fun x hx => (hw x hx).continuousAt.continuousWithinAt
  have cp : ContinuousOn p (Set.Icc X (2*X)) :=
    fun x hx => (hp x hx).continuousAt.continuousWithinAt
  have cf : ContinuousOn φ (Set.Icc X (2*X)) :=
    fun x hx => (hφ x hx).continuousAt.continuousWithinAt
  have cu : ContinuousOn U (Set.Icc X (2*X)) :=
    ((hw'.mul cp).sub (cw.mul hq)).div (cp.pow 2) (fun x hx => pow_ne_zero _ (ne x hx))
  have cv : ContinuousOn V (Set.Icc X (2*X)) := (Real.continuous_cos.comp_continuousOn cf).mul cp
  have edge (x) (hx : x ∈ Set.Icc X (2*X)) : |u x * v x| ≤ A/c := by
    rw [abs_mul, show u x = w x / p x from rfl, abs_div]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans
      (by have := (bound x hx).1; have := (bound x hx).2.2.1; gcongr)
  have bulk : |∫ x in X..(2*X), U x * v x| ≤ 5*A/c := by
    rw [← Real.norm_eq_abs]
    have b : ∀ x ∈ Set.uIoc X (2*X), ‖U x * v x‖ ≤ 5*A/c/X := by
      rw [Set.uIoc_of_le hle]
      intro x hx
      have hx' := Set.Ioc_subset_Icc_self hx
      obtain ⟨b₁,b₂,b₃,b₄⟩ := bound x hx'
      rw [Real.norm_eq_abs, abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans ?_
      unfold U
      rw [abs_div, abs_pow]
      have hpx := hc.trans_le b₃
      calc
        _ ≤ (A/X * |p x| + A * (4 * |p x| / X)) / |p x| ^ 2 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul]
          gcongr
        _ = 5*A/|p x|/X := by field_simp; ring
        _ ≤ _ := by gcongr
    refine (intervalIntegral.norm_integral_le_of_norm_le_const b).trans ?_
    rw [show 2*X-X = X by ring, abs_of_pos hX, div_mul_cancel₀ _ hX.ne']
  have eq : (∫ x in X..(2*X), w x * Real.cos (φ x)) =
      ∫ x in X..(2*X), u x * V x := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hle]
    intro x hx
    dsimp [u,V]
    have := ne x hx
    field_simp
  rw [eq, intervalIntegral.integral_mul_deriv_eq_deriv_mul du dv
    (cu.intervalIntegrable_of_Icc hle) (cv.intervalIntegrable_of_Icc hle)]
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans
    (add_le_add (edge _ (Set.right_mem_Icc.mpr hle)) (edge _ (Set.left_mem_Icc.mpr hle)))) bulk).trans ?_)
  exact le_of_eq (by ring)

-- Separation and relative curvature for the difference phase, after
-- removing the common factor 2π. Here r = 1/n and x,y are shifted
-- integration variables. In the equal-index case take x < y.
set_option maxHeartbeats 2000000 in
theorem OMA.partial_4 (r X M x y m l : ℝ)
    (hr : 0 < r) (hr' : r ≤ 1/2) (hX : 0 < X)
    (hx : X ≤ x) (hy : X ≤ y) (hl : 1 ≤ l) (hm : m ≤ M)
    (hgap : (l+1 ≤ m ∧ |y-x| ≤ r*X/(2*M)) ∨ (l = m ∧ x < y)) :
    let u := m ^ r / x ^ (1-r)
    let v := l ^ r / y ^ (1-r)
    (if l = m then (1-r)*(y-x)/y else r/(2*M)) * u ≤ u - v ∧
    |(r-1)*(u/x-v/y)| ≤ 4 * |u-v| / X := by
  intro u v
  have hlm : l ≤ m := by rcases hgap with h|h <;> linarith
  have hm0 : 0 < m := by linarith
  have hM : 0 < M := hm0.trans_le hm
  have hx0 := hX.trans_le hx
  have hy0 := hX.trans_le hy
  have ha : 0 < 1-r := by linarith
  have ha' : 1-r ≤ 1 := by linarith
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  have ratio : v = u * ((l/m)^r * (x/y)^(1-r)) := by
    unfold u v
    rw [Real.div_rpow (by linarith : 0 ≤ l) hm0.le, Real.div_rpow hx0.le hy0.le]
    field_simp
  have bern (t p : ℝ) (ht : 0 ≤ t) (hp : 0 ≤ p) (hp' : p ≤ 1) :
      t ^ p ≤ 1 + p * (t-1) := by
    simpa using rpow_one_add_le_one_add_mul_self (show -1 ≤ t-1 by linarith) hp hp'
  let δ := if l = m then (1-r)*(y-x)/y else r/(2*M)
  have aux : v ≤ u * (1-δ) ∧ |y-x|/y ≤ 2*δ := by
    rcases hgap with ⟨hl',hg⟩|⟨he,hxy⟩
    · have hne : l ≠ m := by linarith
      simp only [δ, if_neg hne]
      have hδ : |y-x|/y ≤ r/(2*M) := by
        rw [div_le_iff₀ hy0]
        apply hg.trans
        rw [div_mul_eq_mul_div]
        gcongr
      refine ⟨?_, by linarith [show 0 < r/(2*M) by positivity]⟩
      have h₁ : (l/m)^r ≤ 1 - r/M := by
        refine (bern _ _ (by positivity) hr.le (by linarith)).trans ?_
        have h : 1/M ≤ (m-l)/m := by
          calc
            _ ≤ 1/m := one_div_le_one_div_of_le hm0 hm
            _ ≤ _ := by gcongr; linarith
        rw [sub_div, div_self hm0.ne'] at h
        rw [show r/M = r*(1/M) by ring]
        nlinarith
      have h₂ : (x/y)^(1-r) ≤ 1 + r/(2*M) := by
        refine (bern _ _ (by positivity) ha.le ha').trans ?_
        have h : x/y-1 ≤ |y-x|/y := by
          rw [← div_self hy0.ne', ← sub_div]
          gcongr
          exact neg_le_abs (y-x) |>.trans' (by linarith)
        nlinarith [show 0 ≤ |y-x|/y by positivity]
      rw [ratio]
      apply mul_le_mul_of_nonneg_left _ hu.le
      calc
        _ ≤ (1-r/M)*(1+r/(2*M)) := by
          exact mul_le_mul h₁ h₂ (by positivity) ((by positivity : 0 ≤ (l/m)^r).trans h₁)
        _ ≤ _ := by
          rw [show r/(2*M) = (r/M)/2 by ring]
          nlinarith [sq_nonneg (r/M)]
    · simp only [δ, if_pos he]
      rw [ratio, he, div_self hm0.ne', Real.one_rpow, one_mul, abs_of_pos (sub_pos.mpr hxy)]
      constructor
      · apply mul_le_mul_of_nonneg_left _ hu.le
        refine (bern _ _ (by positivity) ha.le ha').trans_eq ?_
        field_simp
        ring
      · rw [← mul_div_assoc, div_le_div_iff_of_pos_right hy0]
        nlinarith
  have sep : δ*u ≤ u-v := by nlinarith [aux.1]
  refine ⟨sep, ?_⟩
  have hd : 0 ≤ δ := by have := aux.2; linarith [show 0 ≤ |y-x|/y by positivity]
  have hvu : v ≤ u := by nlinarith
  have e : u/x-v/y = ((u-v) + v*((y-x)/y))/x := by field_simp; ring
  rw [abs_mul, abs_of_nonpos (show r-1 ≤ 0 by linarith), e, abs_div, abs_of_pos hx0,
    abs_of_nonneg (sub_nonneg.mpr hvu)]
  have he : |(u-v) + v*((y-x)/y)| ≤ 4*(u-v) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hvu), abs_mul, abs_of_pos hv, abs_div, abs_of_pos hy0]
    nlinarith [mul_le_mul hvu aux.2 (by positivity) hu.le]
  calc
    _ ≤ 1 * (4*(u-v)/X) := by gcongr <;> linarith
    _ = _ := one_mul _

-- Both signs of the product-to-sum identity. L is the target saving X^ε.
-- The zero difference phase has to be integrated separately.
set_option maxHeartbeats 4000000 in
theorem OMA.partial_5 (r X M s t m l L σ β : ℝ)
    (hr : 0 < r) (hr' : r ≤ 1/2) (hX : 0 < X)
    (hs : 0 ≤ s) (hs' : s ≤ X) (ht : 0 ≤ t) (ht' : t ≤ X)
    (hl : 1 ≤ l) (hlm : l ≤ m) (hm : m ≤ M)
    (hL : 0 < L) (hsize : M * L ≤ r * X ^ r)
    (hcase : σ = 1 ∨ (σ = -1 ∧ ((l+1 ≤ m ∧ |t-s| ≤ r*X/(2*M)) ∨
      (l = m ∧ L * X / X ^ r ≤ t-s)))) :
    let a := (1-r)/2
    let phase := fun x : ℝ => (2*Real.pi/r) *
      (m ^ r * (x+s) ^ r + σ * (l ^ r * (x+t) ^ r)) + β
    |∫ x in X..(2*X), ((x+s)^a * (x+t)^a) * Real.cos (phase x)| ≤
      7 * (3 * X ^ (1-r)) / (L / (18*X)) := by
  intro a phase
  let w := fun x : ℝ => (x+s)^a * (x+t)^a
  let w' := fun x : ℝ => w x * (a/(x+s) + a/(x+t))
  let u := fun (k z x : ℝ) => k ^ r / (x+z) ^ (1-r)
  let p := fun x => 2*Real.pi * (u m s x + σ * u l t x)
  let q := fun x => 2*Real.pi * ((r-1) * (u m s x/(x+s) + σ * (u l t x/(x+t))))
  let I := Set.Icc X (2*X)
  have hM : 1 ≤ M := by linarith
  have hm' : 1 ≤ m := by linarith
  have ha : 0 ≤ a := by unfold a; linarith
  have hx (x : ℝ) (hx : x ∈ I) : 0 < x := hX.trans_le hx.1
  have dn (z : ℝ) (hz : 0 ≤ z) (x : ℝ) (hx' : x ∈ I) (b : ℝ) :
      HasDerivAt (fun y => (y+z)^b) (b * (x+z)^b / (x+z)) x := by
    have H := hx x hx'
    have h : 0 < x+z := by positivity
    convert ((hasDerivAt_id' x).add_const z).rpow_const (p := b) (Or.inl h.ne') using 1
    rw [Real.rpow_sub_one h.ne']
    ring
  have ue (k z x : ℝ) (hz : 0 ≤ z) (hx' : x ∈ I) :
      u k z x = k^r * (x+z)^(r-1) := by
    have H := hx x hx'
    unfold u
    rw [show r-1 = -(1-r) by ring, Real.rpow_neg (by positivity), div_eq_mul_inv]
  have du (k z : ℝ) (hz : 0 ≤ z) (x : ℝ) (hx' : x ∈ I) :
      HasDerivAt (u k z) ((r-1)*u k z x/(x+z)) x := by
    have H := hx x hx'
    have h : 0 < x+z := by positivity
    unfold u
    have h₁ := (hasDerivAt_const x (k^r)).div (dn z hz x hx' (1-r)) (by dsimp; positivity)
    convert h₁ using 1 <;> try rfl
    field_simp
    ring
  have hw (x : ℝ) (hx' : x ∈ I) : HasDerivAt w (w' x) x := by
    convert (dn s hs x hx' a).mul (dn t ht x hx' a) using 1 <;> try rfl
    dsimp [w',w]
    ring
  have hφ (x : ℝ) (hx' : x ∈ I) : HasDerivAt phase (p x) x := by
    have H := hx x hx'
    convert ((((dn s hs x hx' r).const_mul (m ^ r)).add
      (((dn t ht x hx' r).const_mul (l ^ r)).const_mul σ)).const_mul
        (2*Real.pi/r)).add_const β using 1 <;> try rfl
    unfold p
    rw [ue _ _ _ hs hx', ue _ _ _ ht hx', Real.rpow_sub_one (by positivity : x+s ≠ 0),
      Real.rpow_sub_one (by positivity : x+t ≠ 0)]
    field_simp
  have hp (x : ℝ) (hx' : x ∈ I) : HasDerivAt p (q x) x := by
    convert ((du m s hs x hx').add ((du l t ht x hx').const_mul σ)).const_mul
      (2*Real.pi) using 1 <;> try rfl
    unfold q
    ring
  have cw : ContinuousOn w I := fun x h => (hw x h).continuousAt.continuousWithinAt
  have cu (k z : ℝ) (hz : 0 ≤ z) : ContinuousOn (u k z) I :=
    fun x h => (du k z hz x h).continuousAt.continuousWithinAt
  have cs : ContinuousOn (fun x : ℝ => x+s) I := by fun_prop
  have ct : ContinuousOn (fun x : ℝ => x+t) I := by fun_prop
  have ns (x : ℝ) (h : x ∈ I) : x+s ≠ 0 := by have := hx x h; positivity
  have nt (x : ℝ) (h : x ∈ I) : x+t ≠ 0 := by have := hx x h; positivity
  have cw' : ContinuousOn w' I := cw.mul ((continuousOn_const.div cs ns).add
    (continuousOn_const.div ct nt))
  have cq : ContinuousOn q I := continuousOn_const.mul (continuousOn_const.mul
    (((cu m s hs).div cs ns).add (continuousOn_const.mul ((cu l t ht).div ct nt))))
  refine OMA.partial_3 X _ _ hX (by positivity) (by positivity) w w' phase p q
    hw hφ hp cw' cq ?_
  intro x hx'
  have H := hx x hx'
  have h₁ : X ≤ x+s := by linarith [hx'.1]
  have h₂ : X ≤ x+t := by linarith [hx'.1]
  have h₃ : x+s ≤ 3*X := by linarith [hx'.2]
  have h₄ : x+t ≤ 3*X := by linarith [hx'.2]
  have A : (3*X)^(1-r) ≤ 3 * X^(1-r) := by
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hX.le]
    gcongr
    exact Real.rpow_le_self_of_one_le (by norm_num) (by linarith)
  have W : |w x| ≤ 3 * X^(1-r) := by
    unfold w
    rw [abs_of_nonneg (by positivity)]
    calc
      _ ≤ (3*X)^a * (3*X)^a := by gcongr
      _ = (3*X)^(1-r) := by rw [← Real.rpow_add (by positivity), show a+a = 1-r by unfold a; ring]
      _ ≤ _ := A
  refine ⟨W, ?_, ?_⟩
  · have e : a/(x+s) + a/(x+t) ≤ 1/X := by
      calc
        _ ≤ a/X+a/X := by gcongr
        _ ≤ _ := by rw [← add_div]; gcongr; unfold a; linarith
    unfold w'
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ a/(x+s)+a/(x+t))]
    simpa only [mul_one_div] using mul_le_mul W e (by positivity) (by positivity)
  have hu : 0 < u m s x := by unfold u; positivity
  have hv : 0 < u l t x := by unfold u; positivity
  have U : X^r/(3*X) ≤ u m s x := by
    have hh : X^r/(3*X) = 1/(3*X^(1-r)) := by
      rw [Real.rpow_sub hX, Real.rpow_one]
      field_simp
    rw [hh]
    unfold u
    have hpow : 1 ≤ m^r := Real.one_le_rpow hm' hr.le
    have hpow' : (x+s)^(1-r) ≤ 3 * X^(1-r) :=
      (Real.rpow_le_rpow (by positivity) h₃ (by linarith)).trans A
    gcongr
  have small : L/X^r ≤ r/M := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have sm : r/M ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  have B : L/(18*X) ≤ (L/X^r/6)*u m s x := by
    calc
      _ = (L/X^r/6)*(X^r/(3*X)) := by field_simp; ring
      _ ≤ _ := by gcongr
  have pi : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  unfold p q
  rw [abs_mul, abs_mul (2*Real.pi), abs_of_pos (by positivity : 0 < 2*Real.pi)]
  suffices hh : L/(18*X) ≤ |u m s x + σ*u l t x| ∧
      |(r-1)*(u m s x/(x+s)+σ*(u l t x/(x+t)))| ≤ 4*|u m s x+σ*u l t x|/X by
    refine ⟨hh.1.trans (le_mul_of_one_le_left (abs_nonneg _) pi), ?_⟩
    exact (mul_le_mul_of_nonneg_left hh.2 (by positivity : 0 ≤ 2*Real.pi)).trans_eq (by ring)
  rcases hcase with h|⟨h,hg⟩
  · rw [h, one_mul, one_mul, abs_of_pos (by positivity : 0 < u m s x + u l t x),
      abs_mul, abs_of_nonpos (by linarith : r-1 ≤ 0), abs_of_pos (by positivity)]
    constructor
    · exact B.trans ((mul_le_of_le_one_left hu.le (by linarith)).trans (by linarith))
    · calc
        _ ≤ 4 * (u m s x/X + u l t x/X) := by gcongr <;> linarith
        _ = _ := by ring
  · simp only [h, neg_one_mul, ← sub_eq_add_neg]
    have hg' : (l+1 ≤ m ∧ |x+t-(x+s)| ≤ r*X/(2*M)) ∨ (l=m ∧ x+s < x+t) := by
      rw [show x+t-(x+s) = t-s by ring]
      rcases hg with h'|⟨he,h'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨he, by linarith [show 0 < L*X/X^r by positivity]⟩
    have e := OMA.partial_4 r X M (x+s) (x+t) m l hr hr' hX h₁ h₂ hl hm hg'
    refine ⟨B.trans (le_trans ?_ (e.1.trans (le_abs_self _))), e.2⟩
    apply mul_le_mul_of_nonneg_right _ hu.le
    split
    · next he =>
        have ht'' : L*X/X^r ≤ t-s := by rcases hg with h'|h' <;> linarith
        rw [show x+t-(x+s) = t-s by ring, le_div_iff₀ (by positivity)]
        calc
          _ ≤ L/X^r/6 * (3*X) := by gcongr
          _ = (1/2)*(L*X/X^r) := by ring
          _ ≤ _ := by gcongr <;> linarith
    · rw [show r/(2*M) = r/M/2 by ring]
      linarith [show 0 < L/X^r by positivity]

-- The zero-frequency contribution, including the translated interval.
theorem OMA.partial_6 (X r L s : ℝ) (hX : 0 < X) (hr : 0 < r)
    (hr' : r ≤ 1/2) (hL : 0 < L) (hs : 0 ≤ s) (hs' : s ≤ X/L) :
    |(∫ x in X..(2*X), (x+s)^(1-r)) -
      X * X^(1-r) * ((2^(2-r) - 1)/(2-r))| ≤ 2 * X^(1-r) / L * X := by
  have ha : 0 ≤ 1-r := by linarith
  have hle : X ≤ 2*X := by linarith
  have eq : (∫ x in X..(2*X), x^(1-r)) =
      X * X^(1-r) * ((2^(2-r) - 1)/(2-r)) := by
    rw [integral_rpow (Or.inl (by linarith)), Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hX.le,
      Real.rpow_add hX, Real.rpow_one, show 1-r+1 = 2-r by ring]
    ring
  have hf (s : ℝ) : Continuous (fun x : ℝ => (x+s)^(1-r)) :=
    (continuous_id.add continuous_const).rpow_const (fun _ => Or.inr ha)
  have hg : Continuous (fun x : ℝ => x^(1-r)) := by simpa using hf 0
  rw [← eq, ← intervalIntegral.integral_sub ((hf s).intervalIntegrable _ _)
    (hg.intervalIntegrable _ _), ← Real.norm_eq_abs]
  have hb : ∀ x ∈ Set.uIoc X (2*X), ‖(x+s)^(1-r) - x^(1-r)‖ ≤ 2*X^(1-r)/L := by
    rw [Set.uIoc_of_le hle]
    intro x hx
    have hx0 := hX.trans hx.1
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hx0.le
      (by linarith : x ≤ x+s) ha))]
    have h : s/x ≤ 1/L := by
      rw [div_le_iff₀ hx0, one_div, inv_mul_eq_div]
      exact hs'.trans (by gcongr; exact hx.1.le)
    have h₁ : x^(1-r) ≤ 2*X^(1-r) := by
      refine (Real.rpow_le_rpow hx0.le hx.2 ha).trans ?_
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hX.le]
      gcongr
      exact Real.rpow_le_self_of_one_le (by norm_num) (by linarith)
    have h₂ : (1+s/x)^(1-r) ≤ 1+1/L := by
      refine (rpow_one_add_le_one_add_mul_self (by linarith [show 0 ≤ s/x by positivity])
        ha (by linarith)).trans ?_
      nlinarith [show 0 ≤ s/x by positivity]
    rw [show x+s = x*(1+s/x) by field_simp, Real.mul_rpow hx0.le (by positivity)]
    calc
      _ ≤ x^(1-r)*(1+1/L) - x^(1-r) := by gcongr
      _ = x^(1-r)/L := by ring
      _ ≤ _ := by gcongr
  simpa only [show 2*X-X = X by ring, abs_of_pos hX] using
    intervalIntegral.norm_integral_le_of_norm_le_const hb

-- Uniform estimate for one product of real Voronoi modes. For equal
-- indices order the shifts first. Symmetry supplies the opposite order.
set_option maxHeartbeats 3000000 in
theorem OMA.partial_7 (r X M s t m l L β : ℝ)
    (hr : 0 < r) (hr' : r ≤ 1/2) (hX : 0 < X)
    (hs : 0 ≤ s) (hs' : s ≤ X) (ht : 0 ≤ t) (ht' : t ≤ X)
    (hl : 1 ≤ l) (hlm : l ≤ m) (hm : m ≤ M)
    (hL : 0 < L) (hsize : M * L ≤ r * X ^ r)
    (hcase : (l+1 ≤ m ∧ |t-s| ≤ r*X/(2*M)) ∨
      (l = m ∧ L * X / X ^ r ≤ t-s) ∨ (l = m ∧ t = s ∧ s ≤ X/L)) :
    let f := fun (k z x : ℝ) => (x+z)^((1-r)/2) *
      Real.cos ((2*Real.pi/r)*(k^r*(x+z)^r)+β)
    |(∫ x in X..(2*X), f m s x * f l t x) -
      (if l = m ∧ t = s then X * X^(1-r) * ((2^(2-r)-1)/(2-r))/2 else 0)| ≤
        378 * X^(1-r) / L * X := by
  intro f
  let a := (1-r)/2
  let w := fun x : ℝ => (x+s)^a * (x+t)^a
  let g := fun (σ x : ℝ) => w x * Real.cos ((2*Real.pi/r) *
      (m ^ r * (x+s) ^ r + σ * (l ^ r * (x+t) ^ r)) + (1+σ)*β)
  let D := if l = m ∧ t = s then X * X^(1-r) * ((2^(2-r)-1)/(2-r)) else 0
  let E := 378 * X^(1-r) / L * X
  have ha : 0 ≤ a := by unfold a; linarith
  have cg (σ : ℝ) : Continuous (g σ) := by
    unfold g w
    fun_prop (disch := first | positivity | right; positivity)
  have eq (x : ℝ) : f m s x * f l t x = (1/2 : ℝ) * (g 1 x + g (-1) x) := by
    dsimp [f,g,w,a]
    rw [show (2*Real.pi/r)*(m^r*(x+s)^r + 1*(l^r*(x+t)^r)) + (1+1)*β =
      ((2*Real.pi/r)*(m^r*(x+s)^r)+β) + ((2*Real.pi/r)*(l^r*(x+t)^r)+β) by ring,
      show (2*Real.pi/r)*(m^r*(x+s)^r + -1*(l^r*(x+t)^r)) + (1+ -1)*β =
      ((2*Real.pi/r)*(m^r*(x+s)^r)+β) - ((2*Real.pi/r)*(l^r*(x+t)^r)+β) by ring,
      Real.cos_add (_ + β) (_ + β), Real.cos_sub (_ + β) (_ + β)]
    ring
  have osc (σ : ℝ) (hσ : σ = 1 ∨ (σ = -1 ∧ ((l+1 ≤ m ∧ |t-s| ≤ r*X/(2*M)) ∨
      (l = m ∧ L * X / X ^ r ≤ t-s)))) :
      |∫ x in X..(2*X), g σ x| ≤ E := by
    refine (OMA.partial_5 r X M s t m l L σ ((1+σ)*β) hr hr' hX hs hs' ht ht'
      hl hlm hm hL hsize hσ).trans_eq ?_
    unfold E
    field_simp
    <;> ring
  have plus := osc 1 (Or.inl rfl)
  have minus : |(∫ x in X..(2*X), g (-1) x) - D| ≤ E := by
    by_cases h : l = m ∧ t = s
    · have hsmall : s ≤ X/L := by
        rcases hcase with h'|h'|h'
        · linarith [h.1]
        · linarith [h.2, show 0 < L*X/X^r by positivity]
        · exact h'.2.2
      have ex : (∫ x in X..(2*X), g (-1) x) = ∫ x in X..(2*X), (x+s)^(1-r) := by
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le (by linarith : X ≤ 2*X)]
        intro x hx
        have hxs : 0 < x+s := by linarith [hx.1]
        simp [g,w,h.1,h.2, ← Real.rpow_add hxs, show a+a = 1-r by unfold a; ring]
      rw [ex, show D = _ from if_pos h]
      exact (OMA.partial_6 X r L s hX hr hr' hL hs hsmall).trans (by unfold E; gcongr; norm_num)
    · rw [show D = 0 from if_neg h, sub_zero]
      exact osc (-1) (Or.inr ⟨rfl, by tauto⟩)
  simp_rw [eq]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    ((cg 1).intervalIntegrable _ _) ((cg (-1)).intervalIntegrable _ _)]
  rw [show (if l = m ∧ t = s then X * X^(1-r) * ((2^(2-r)-1)/(2-r))/2 else 0) = D/2 by
    unfold D; split <;> simp]
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp plus).1, (abs_le.mp plus).2,
    (abs_le.mp minus).1, (abs_le.mp minus).2]

-- The scales required for the uniform product estimate hold eventually.
theorem OMA.partial_8 (r ε θ : ℝ) (ht : 0 < θ) (hte : θ < ε) (he : ε < r/2)
    (Δ : ℝ → ℝ) (hd : ∀ᶠ X : ℝ in atTop, X ^ (1-r+ε) ≤ Δ X ∧ Δ X ≤ X ^ (1-ε)) :
    ∀ᶠ X : ℝ in atTop, 0 < Δ X ∧ Δ X ≤ X ∧
      (X ^ θ) * X ^ ε ≤ r * X ^ r ∧ Δ X ≤ r*X/(2*X^θ) ∧
      X ^ ε * X / X ^ r ≤ Δ X ∧ Δ X ≤ X / X ^ ε := by
  have hr : 0 < r := by linarith
  filter_upwards [hd, eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (show 0 < ε-θ by linarith)).eventually (eventually_ge_atTop (2/r)),
    (tendsto_rpow_atTop (show 0 < r-(θ+ε) by linarith)).eventually (eventually_ge_atTop (1/r))]
    with X h hX h₁ h₂
  have hx : 0 < X := by linarith
  change 2/r ≤ X^(ε-θ) at h₁
  change 1/r ≤ X^(r-(θ+ε)) at h₂
  rw [Real.rpow_sub hx, div_le_div_iff₀ hr (by positivity)] at h₁ h₂
  rw [Real.rpow_add hx, Real.rpow_sub hx, Real.rpow_sub hx, Real.rpow_one] at h
  refine ⟨lt_of_lt_of_le (by positivity) h.1, h.2.trans ?_, ?_, h.2.trans ?_, ?_, h.2⟩
  · exact div_le_self hx.le (Real.one_le_rpow hX (by linarith))
  · rw [← Real.rpow_add hx]
    linarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h₁ hx.le]
  · exact le_trans (le_of_eq (by ring)) h.1
