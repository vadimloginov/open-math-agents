import OMAStatements.S_mo_51370
import Mathlib

-- Problem: mo-51370
-- Upstream: https://mathoverflow.net/questions/51370
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux51370

lemma hasDerivAt_tp (m : ℕ) (y : ℝ) :
    HasDerivAt (fun y : ℝ => (max 0 y) ^ (m + 2)) (((m + 2 : ℕ) : ℝ) * (max 0 y) ^ (m + 1)) y := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · have h : (fun y : ℝ => (max 0 y) ^ (m + 2)) =ᶠ[nhds y] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hy] with z hz
      simp [max_eq_left (le_of_lt (Set.mem_Iio.1 hz))]
    rw [max_eq_left hy.le]
    simpa using (hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq h
  · have h1 : HasDerivWithinAt (fun y : ℝ => (max 0 y) ^ (m + 2)) 0 (Set.Iic 0) 0 := by
      apply (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr
      · intro z hz; simp [max_eq_left (show z ≤ 0 from hz)]
      · simp
    have h2 : HasDerivWithinAt (fun y : ℝ => (max 0 y) ^ (m + 2)) 0 (Set.Ici 0) 0 := by
      have := (hasDerivAt_pow (m + 2) (0:ℝ)).hasDerivWithinAt (s := Set.Ici 0)
      simp at this
      apply this.congr
      · intro z hz; simp [max_eq_right (show 0 ≤ z from hz)]
      · simp
    have := h1.union h2
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at this
    simpa using this
  · have h : (fun y : ℝ => (max 0 y) ^ (m + 2)) =ᶠ[nhds y] fun z => z ^ (m + 2) := by
      filter_upwards [Ioi_mem_nhds hy] with z hz
      simp [max_eq_right (le_of_lt (Set.mem_Ioi.1 hz))]
    rw [max_eq_right hy.le]
    have := (hasDerivAt_pow (m + 2) y).congr_of_eventuallyEq h
    simpa using this

lemma contDiff_tp : ∀ n : ℕ, ContDiff ℝ n (fun y : ℝ => (max 0 y) ^ (n + 1))
  | 0 => by
    rw [Nat.cast_zero, contDiff_zero]
    exact (continuous_const.max continuous_id).pow _
  | n + 1 => by
    have hd : deriv (fun y : ℝ => (max 0 y) ^ (n + 1 + 1)) =
        fun y => ((n + 2 : ℕ) : ℝ) * (max 0 y) ^ (n + 1) :=
      funext fun y => (hasDerivAt_tp n y).deriv
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl,
      contDiff_succ_iff_deriv]
    refine ⟨fun y => (hasDerivAt_tp n y).differentiableAt, by simp, ?_⟩
    rw [hd]; exact contDiff_const.mul (contDiff_tp n)

lemma contDiff_integral (G : ℝ → ℝ) (a : ℝ) (n : ℕ) (hG : ContDiff ℝ n G) :
    ContDiff ℝ (n + 1 : ℕ) (fun x => ∫ t in a..x, G t) := by
  have hc : Continuous G := hG.continuous
  have hd : ∀ x, HasDerivAt (fun x => ∫ t in a..x, G t) (G x) x :=
    fun x => (hc.integral_hasStrictDerivAt a x).hasDerivAt
  rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl,
    contDiff_succ_iff_deriv]
  refine ⟨fun x => (hd x).differentiableAt, by simp, ?_⟩
  rw [show deriv (fun x => ∫ t in a..x, G t) = G from funext fun x => (hd x).deriv]
  exact hG

lemma exists_antideriv (p : Polynomial ℝ) : ∃ q : Polynomial ℝ, Polynomial.derivative q = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp; obtain ⟨b, hb⟩ := hq; exact ⟨a + b, by simp [ha, hb]⟩
  | monomial n c =>
    refine ⟨Polynomial.monomial (n + 1) (c / (n + 1)), ?_⟩
    rw [Polynomial.derivative_monomial]
    simp only [add_tsub_cancel_right, Nat.cast_add, Nat.cast_one]
    congr 1
    field_simp

lemma int_poly (H : ℝ → ℝ) (a b : ℝ) (p : Polynomial ℝ)
    (h : ∀ t ∈ Set.Icc a b, H t = p.eval t) :
    ∃ q : Polynomial ℝ, ∀ x ∈ Set.Icc a b, ∫ t in a..x, H t = q.eval x := by
  obtain ⟨r, hr⟩ := exists_antideriv p
  refine ⟨r - Polynomial.C (r.eval a), fun x hx => ?_⟩
  have h1 : ∫ t in a..x, H t = ∫ t in a..x, p.eval t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hx.1] at ht
    exact h t ⟨ht.1, ht.2.trans hx.2⟩
  rw [h1, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => r.eval t)]
  · simp
  · intro t _; rw [← hr]; exact r.hasDerivAt t
  · exact (Polynomial.continuous p).intervalIntegrable _ _

theorem main_aux (ρ : ℝ) (hρ : 0 < ρ) (k : ℕ) : ∃ f : ℝ → ℝ,
    ContDiff ℝ k f ∧ ConvexOn ℝ Set.univ f ∧
    (∀ x : ℝ, ρ ≤ |x - 1| → f x = max 0 (1 - x)) ∧
    (∃ p : Polynomial ℝ, ∀ x : ℝ, |x - 1| ≤ ρ → f x = p.eval x) ∧
    (∀ x : ℝ, max 0 (1 - x) ≤ f x ∧ f x ≤ max 0 (1 - x) + ρ) := by
  set a := 1 - ρ with ha
  set b := 1 + ρ with hb
  set G0 : ℝ → ℝ := fun t => (max 0 (ρ ^ 2 - (t - 1) ^ 2)) ^ (k + 1) with hG0
  have G0cd : ContDiff ℝ k G0 :=
    (contDiff_tp k).comp (contDiff_const.sub ((contDiff_id.sub contDiff_const).pow 2))
  have G0c : Continuous G0 := G0cd.continuous
  have G0nn : ∀ t, 0 ≤ G0 t := fun t => pow_nonneg (le_max_left _ _) _
  have G0out : ∀ t, ρ ≤ |t - 1| → G0 t = 0 := by
    intro t ht
    have : ρ ^ 2 ≤ (t - 1) ^ 2 := by rw [← sq_abs (t - 1)]; nlinarith
    simp [G0, max_eq_left (by linarith : ρ ^ 2 - (t - 1) ^ 2 ≤ 0)]
  have G0in : ∀ t, |t - 1| ≤ ρ → G0 t = (ρ ^ 2 - (t - 1) ^ 2) ^ (k + 1) := by
    intro t ht
    have : (t - 1) ^ 2 ≤ ρ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (t - 1)]
    simp [G0, max_eq_right (by linarith : 0 ≤ ρ ^ 2 - (t - 1) ^ 2)]
  have G0sym : ∀ t, G0 (2 - t) = G0 t := by intro t; simp only [G0]; ring_nf
  set M := ∫ t in a..b, G0 t with hM
  have Mpos : 0 < M := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (G0c.intervalIntegrable _ _)
    · intro t ht
      have h1 : |t - 1| < ρ := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [G0in t h1.le]
      apply pow_pos
      have : (t - 1) ^ 2 < ρ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (t - 1)]
      linarith
    · linarith
  set G : ℝ → ℝ := fun t => G0 t / M with hGdef
  have Gc : Continuous G := G0c.div_const M
  have Gcd : ContDiff ℝ k G := G0cd.div_const M
  have Gnn : ∀ t, 0 ≤ G t := fun t => div_nonneg (G0nn t) Mpos.le
  have Gout : ∀ t, ρ ≤ |t - 1| → G t = 0 := fun t ht => by simp [G, G0out t ht]
  set F1 : ℝ → ℝ := fun x => ∫ t in a..x, G t with hF1
  have F1d : ∀ x, HasDerivAt F1 (G x) x := fun x => (Gc.integral_hasStrictDerivAt a x).hasDerivAt
  have F1c : Continuous F1 := continuous_iff_continuousAt.2 fun x => (F1d x).continuousAt
  have F1cd : ContDiff ℝ k F1 :=
    (contDiff_integral G a k Gcd).of_le (by exact_mod_cast Nat.le_succ k)
  have F1b : F1 b = 1 := by
    simp only [F1, G]; rw [intervalIntegral.integral_div, ← hM, div_self Mpos.ne']
  have F1lo : ∀ x, x ≤ a → F1 x = 0 := by
    intro x hx
    simp only [F1]
    rw [intervalIntegral.integral_congr (g := fun _ => 0)]
    · simp
    · intro t ht
      rw [Set.uIcc_of_ge hx] at ht
      exact Gout t (by rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2])
  have F1hi : ∀ x, b ≤ x → F1 x = 1 := by
    intro x hx
    have := intervalIntegral.integral_add_adjacent_intervals (Gc.intervalIntegrable (μ := MeasureTheory.volume) a b)
      (Gc.intervalIntegrable b x)
    simp only [F1] at F1b ⊢
    rw [← this, F1b, intervalIntegral.integral_congr (g := fun _ => 0)]
    · simp
    · intro t ht
      rw [Set.uIcc_of_le hx] at ht
      exact Gout t (by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1])
  have F1mono : Monotone F1 := monotone_of_deriv_nonneg (fun x => (F1d x).differentiableAt)
    (fun x => by rw [(F1d x).deriv]; exact Gnn x)
  have F1nn : ∀ x, 0 ≤ F1 x := fun x =>
    (F1lo (min x a) (min_le_right _ _)).symm.le.trans (F1mono (min_le_left _ _))
  have F1le : ∀ x, F1 x ≤ 1 := fun x =>
    (F1mono (le_max_left x b)).trans (F1hi _ (le_max_right _ _)).le
  have F1sym : ∀ s, F1 (2 - s) + F1 s = 1 := by
    have hdiff : ∀ s, HasDerivAt (fun s => F1 (2 - s) + F1 s) (G (2 - s) * (-1) + G s) s := by
      intro s
      have h1 : HasDerivAt (fun s : ℝ => 2 - s) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub 2
      exact ((F1d (2 - s)).comp s h1).add (F1d s)
    have hc := is_const_of_deriv_eq_zero (fun s => (hdiff s).differentiableAt)
      (fun s => by rw [(hdiff s).deriv]; simp only [G, G0sym]; ring)
    intro s
    have := hc s b
    try simp only at this
    rw [this, show 2 - b = a by ring, F1lo a le_rfl, F1b]; ring
  set F2 : ℝ → ℝ := fun x => ∫ t in a..x, F1 t with hF2
  have F2d : ∀ x, HasDerivAt F2 (F1 x) x := fun x => (F1c.integral_hasStrictDerivAt a x).hasDerivAt
  have F2cd : ContDiff ℝ k F2 :=
    (contDiff_integral F1 a k F1cd).of_le (by exact_mod_cast Nat.le_succ k)
  have F2lo : ∀ x, x ≤ a → F2 x = 0 := by
    intro x hx; simp only [F2]
    rw [intervalIntegral.integral_congr (g := fun _ => 0)]
    · simp
    · intro t ht; rw [Set.uIcc_of_ge hx] at ht; exact F1lo t ht.2
  have F2sym : ∀ s, F2 s - F2 (2 - s) = s - 1 := by
    have hdiff : ∀ s, HasDerivAt (fun s => F2 s - F2 (2 - s) - s)
        (F1 s - F1 (2 - s) * (-1) - 1) s := by
      intro s
      have h1 : HasDerivAt (fun s : ℝ => 2 - s) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub 2
      exact ((F2d s).sub ((F2d (2 - s)).comp s h1)).sub (hasDerivAt_id s)
    have hc := is_const_of_deriv_eq_zero (fun s => (hdiff s).differentiableAt)
      (fun s => by rw [(hdiff s).deriv]; linarith [F1sym s])
    intro s
    have := hc s 1
    try simp only at this
    norm_num at this
    linarith
  have F2b : F2 b = ρ := by
    have := F2sym b
    rw [show 2 - b = a by ring, F2lo a le_rfl] at this
    linarith
  have F2hi : ∀ x, b ≤ x → F2 x = x - 1 := by
    intro x hx
    have := intervalIntegral.integral_add_adjacent_intervals (F1c.intervalIntegrable (μ := MeasureTheory.volume) a b)
      (F1c.intervalIntegrable b x)
    simp only [F2] at F2b ⊢
    rw [← this, F2b, intervalIntegral.integral_congr (g := fun _ => 1)]
    · simp; ring
    · intro t ht; rw [Set.uIcc_of_le hx] at ht; exact F1hi t ht.1
  have F2mono : Monotone F2 := monotone_of_deriv_nonneg (fun x => (F2d x).differentiableAt)
    (fun x => by rw [(F2d x).deriv]; exact F1nn x)
  have F2nn : ∀ x, 0 ≤ F2 x := fun x =>
    (F2lo (min x a) (min_le_right _ _)).symm.le.trans (F2mono (min_le_left _ _))
  set f : ℝ → ℝ := fun x => F2 x + (1 - x) with hf
  have fd : ∀ x, HasDerivAt f (F1 x - 1) x := fun x => by
    have := (F2d x).add ((hasDerivAt_id x).const_sub 1)
    rw [show F1 x - 1 = F1 x + -1 by ring]; exact this
  have fanti : Antitone f := antitone_of_deriv_nonpos (fun x => (fd x).differentiableAt)
    (fun x => by rw [(fd x).deriv]; linarith [F1le x])
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · exact F2cd.add (contDiff_const.sub contDiff_id)
  · apply Monotone.convexOn_univ_of_deriv (fun x => (fd x).differentiableAt)
    rw [show deriv f = fun x => F1 x - 1 from funext fun x => (fd x).deriv]
    intro x y hxy
    simp only
    linarith [F1mono hxy]
  · intro x hx
    rcases le_abs'.1 hx with h | h
    · simp only [f]; rw [F2lo x (by linarith), max_eq_right (by linarith)]; ring
    · simp only [f]; rw [F2hi x (by linarith), max_eq_left (by linarith)]; ring
  · have hG : ∀ t ∈ Set.Icc a b, G t = (Polynomial.C (1 / M) *
        (Polynomial.C (ρ ^ 2) - (Polynomial.X - Polynomial.C 1) ^ 2) ^ (k + 1)).eval t := by
      intro t ht
      have : |t - 1| ≤ ρ := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simp only [G]; rw [G0in t this]; simp; ring
    obtain ⟨q1, hq1⟩ := int_poly G a b _ hG
    obtain ⟨q2, hq2⟩ := int_poly F1 a b q1 hq1
    refine ⟨q2 + 1 - Polynomial.X, fun x hx => ?_⟩
    have hx' : x ∈ Set.Icc a b :=
      ⟨by linarith [(abs_le.1 hx).1], by linarith [(abs_le.1 hx).2]⟩
    simp only [f]; rw [show F2 x = q2.eval x from hq2 x hx']; simp; ring
  · intro x
    constructor
    · apply max_le
      · have := fanti (le_max_left x b)
        simp only [f] at this ⊢; rw [F2hi _ (le_max_right _ _)] at this; linarith
      · simp only [f]; linarith [F2nn x]
    · have := fanti (min_le_left x a)
      simp only [f] at this ⊢; rw [F2lo _ (min_le_right _ _)] at this
      rcases le_total x a with h | h
      · rw [min_eq_left h] at this; linarith [le_max_right 0 (1 - x)]
      · rw [min_eq_right h] at this; linarith [le_max_left 0 (1 - x)]

end OMA.Aux51370

theorem OMA.solution : type_of% @OMA.S_mo_51370.main := by
  intro ρ hρ k
  exact OMA.Aux51370.main_aux ρ hρ k
