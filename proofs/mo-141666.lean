import OMAStatements.S_mo_141666
import Mathlib

-- Problem: mo-141666
-- Upstream: https://mathoverflow.net/questions/141666
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace OMA.Aux141666
open OMA.S_mo_141666 Real

lemma floor_eq (m : ℕ) (x : ℝ) (h1 : (m:ℝ) ≤ x) (h2 : x < m + 1) :
    ((⌊x⌋ : ℤ) : ℝ) = (m : ℝ) := by
  have : ⌊x⌋ = (m : ℤ) := by
    rw [Int.floor_eq_iff]; push_cast; exact ⟨h1, h2⟩
  rw [this]; simp

lemma f_eq (m : ℕ) (x : ℝ) (h1 : (m:ℝ) ≤ x) (h2 : x < m + 1) :
    f x = sin (π * (Gamma m + 1) / m + π * (Gamma x - Gamma m) / m) := by
  unfold f
  rw [floor_eq m x h1 h2]
  congr 1
  ring

lemma f_nat (m : ℕ) : f m = sin (π * (Gamma m + 1) / m) := by
  rw [f_eq m m le_rfl (by linarith)]
  simp

lemma wilson (m : ℕ) (hm : 2 ≤ m) : f m = 0 ↔ m.Prime := by
  rw [f_nat m]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Nat.prime_iff_fac_equiv_neg_one (by omega)]
  simp only [Nat.add_sub_cancel]
  have hG : Gamma ((k+1 : ℕ) : ℝ) = ((Nat.factorial k : ℕ) : ℝ) := by
    push_cast; exact Real.Gamma_nat_eq_factorial k
  rw [hG, Real.sin_eq_zero_iff]
  have hpos : (0:ℝ) < ((k+1 : ℕ) : ℝ) := by positivity
  rw [eq_neg_iff_add_eq_zero]
  rw [show ((Nat.factorial k : ℕ) : ZMod (k+1)) + 1 = ((Nat.factorial k + 1 : ℕ) : ZMod (k+1)) by push_cast; ring]
  rw [ZMod.natCast_eq_zero_iff]
  constructor
  · rintro ⟨z, hz⟩
    rw [eq_div_iff hpos.ne'] at hz
    have h1 : π * ((z : ℝ) * ((k+1 : ℕ) : ℝ) - ((Nat.factorial k + 1 : ℕ) : ℝ)) = 0 := by
      push_cast at hz ⊢
      linear_combination hz
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h pi_ne_zero
    · have h2 : (z : ℝ) * ((k+1 : ℕ) : ℝ) = ((Nat.factorial k + 1 : ℕ) : ℝ) := by linarith
      have h3 : z * ((k+1 : ℕ) : ℤ) = ((Nat.factorial k + 1 : ℕ) : ℤ) := by exact_mod_cast h2
      exact Int.natCast_dvd_natCast.mp ⟨z, by rw [← h3, mul_comm]⟩
  · rintro ⟨q, hq⟩
    refine ⟨q, ?_⟩
    rw [eq_div_iff hpos.ne']
    have : ((Nat.factorial k + 1 : ℕ) : ℝ) = ((k+1 : ℕ) : ℝ) * (q : ℝ) := by exact_mod_cast hq
    push_cast at this ⊢
    linear_combination (-π) * this

lemma gamma_three_halves_lt_one : Gamma (3/2) < 1 := by
  have h : Gamma (3/2) = 1/2 * Gamma (1/2) := by
    rw [show (3/2:ℝ) = 1/2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  rw [h, Real.Gamma_one_half_eq]
  have : √π < 2 := by
    rw [show (2:ℝ) = √4 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt pi_pos.le pi_lt_four
  linarith

lemma gamma_bounds (m : ℕ) (hm : 2 ≤ m) : ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ x : ℝ, (m:ℝ) < x →
    x < m + 1 → c * (x - m) ≤ Gamma x - Gamma m ∧ Gamma x - Gamma m ≤ K * (x - m) := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hG1 : 1 ≤ Gamma m := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    push_cast; rw [Real.Gamma_nat_eq_factorial]; exact_mod_cast Nat.factorial_pos k
  have h32 := gamma_three_halves_lt_one
  have hconv := Real.convexOn_Gamma
  have hmem : ∀ y : ℝ, 0 < y → y ∈ Set.Ioi (0:ℝ) := fun y hy => hy
  refine ⟨(Gamma (3/2) - Gamma m) / (3/2 - m), (Gamma (m+1) - Gamma m) / (m + 1 - m), ?_, ?_, ?_⟩
  · apply div_pos_of_neg_of_neg <;> linarith
  · have : Gamma (m+1) = m * Gamma m := Real.Gamma_add_one (by positivity)
    apply div_nonneg _ (by linarith)
    nlinarith
  · intro x hx1 hx2
    have hxpos : 0 < x := by linarith
    constructor
    · have := hconv.secant_mono (a := m) (x := 3/2) (y := x) (hmem _ (by linarith))
        (hmem _ (by norm_num)) (hmem _ hxpos) (by intro h; linarith) (by intro h; linarith)
        (by linarith)
      rw [le_div_iff₀ (by linarith)] at this; exact this
    · have := hconv.secant_mono (a := m) (x := x) (y := m+1) (hmem _ (by linarith))
        (hmem _ hxpos) (hmem _ (by linarith)) (by intro h; linarith) (by intro h; linarith)
        (by linarith)
      rw [div_le_iff₀ (by linarith)] at this; exact this

lemma key (m : ℕ) (hm : 2 ≤ m) : ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ x : ℝ, (m:ℝ) < x → x < m + 1 →
    ∃ y, f x = sin (π * (Gamma m + 1) / m + y) ∧ c * (x - m) ≤ y ∧ y ≤ K * (x - m) := by
  obtain ⟨c, K, hc, hK, h⟩ := gamma_bounds m hm
  have hm' : (0:ℝ) < m := by
    have : (2:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  refine ⟨π * c / m, π * K / m, by positivity, by positivity, fun x hx1 hx2 => ?_⟩
  obtain ⟨h1, h2⟩ := h x hx1 hx2
  refine ⟨π * (Gamma x - Gamma m) / m, f_eq m x hx1.le hx2, ?_, ?_⟩
  · rw [show π * c / m * (x - m) = π * (c * (x - m)) / m by ring]
    gcongr
  · rw [show π * K / m * (x - m) = π * (K * (x - m)) / m by ring]
    gcongr

lemma upperB (m : ℕ) (hm : 2 ≤ m) (hp : m.Prime) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, (m:ℝ) < x →
    x < m + 1 → |f x| ≤ K * (x - m) := by
  obtain ⟨c, K, hc, hK, h⟩ := key m hm
  have hs : sin (π * (Gamma m + 1) / m) = 0 := by rw [← f_nat]; exact (wilson m hm).mpr hp
  refine ⟨K, hK, fun x hx1 hx2 => ?_⟩
  obtain ⟨y, hfy, hy1, hy2⟩ := h x hx1 hx2
  have hy0 : 0 ≤ y := le_trans (mul_nonneg hc.le (by linarith)) hy1
  rw [hfy, sin_add, hs, zero_mul, zero_add, abs_mul]
  calc |cos (π * (Gamma m + 1) / m)| * |sin y| ≤ 1 * |sin y| :=
        mul_le_mul_of_nonneg_right (abs_cos_le_one _) (abs_nonneg _)
    _ ≤ |y| := by rw [one_mul]; exact abs_sin_le_abs
    _ = y := abs_of_nonneg hy0
    _ ≤ K * (x - m) := hy2

lemma lowerC (m : ℕ) (hm : 2 ≤ m) (hp : m.Prime) : ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ x : ℝ,
    (m:ℝ) < x → x < m + δ → c * (x - m) ≤ |f x| := by
  obtain ⟨c, K, hc, hK, h⟩ := key m hm
  set θ := π * (Gamma m + 1) / m
  have hs : sin θ = 0 := by rw [← f_nat]; exact (wilson m hm).mpr hp
  have hcos : |cos θ| = 1 := by
    have h1 := sin_sq_add_cos_sq θ
    rw [hs] at h1
    have h2 : |cos θ| ^ 2 = 1 := by rw [sq_abs]; linarith
    have h3 := abs_nonneg (cos θ)
    nlinarith
  refine ⟨2 / π * c, min 1 (1 / (K + 1)), by positivity, by positivity, fun x hx1 hx2 => ?_⟩
  have hxa : x - m < 1 := by linarith [min_le_left 1 (1 / (K + 1))]
  have hxb : x - m < 1 / (K + 1) := by linarith [min_le_right 1 (1 / (K + 1))]
  obtain ⟨y, hfy, hy1, hy2⟩ := h x hx1 (by linarith)
  have hy0 : 0 ≤ y := le_trans (mul_nonneg hc.le (by linarith)) hy1
  have hKx : (K + 1) * (x - m) < 1 := by
    rw [lt_div_iff₀ (by linarith)] at hxb; linarith
  have hyle : y ≤ π / 2 := by
    have : K * (x - m) ≤ (K + 1) * (x - m) := by nlinarith
    have := pi_gt_three
    linarith
  rw [hfy, sin_add, hs, zero_mul, zero_add, abs_mul, hcos, one_mul]
  calc 2 / π * c * (x - m) = 2 / π * (c * (x - m)) := by ring
    _ ≤ 2 / π * y := by gcongr
    _ ≤ sin y := mul_le_sin hy0 hyle
    _ ≤ |sin y| := le_abs_self _

lemma lowerD (m : ℕ) (hm : 2 ≤ m) (hp : ¬ m.Prime) : ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ x : ℝ,
    (m:ℝ) < x → x < m + δ → c ≤ |f x| := by
  obtain ⟨c, K, hc, hK, h⟩ := key m hm
  set θ := π * (Gamma m + 1) / m
  have hs : sin θ ≠ 0 := by
    intro h0; apply hp; rw [← wilson m hm, f_nat]; exact h0
  have hs' : 0 < |sin θ| := abs_pos.mpr hs
  refine ⟨|sin θ| / 2, min 1 (|sin θ| / (2 * (K + 1))), by positivity, by positivity,
    fun x hx1 hx2 => ?_⟩
  have hxa : x - m < 1 := by linarith [min_le_left 1 (|sin θ| / (2 * (K + 1)))]
  have hxb : x - m < |sin θ| / (2 * (K + 1)) := by
    linarith [min_le_right 1 (|sin θ| / (2 * (K + 1)))]
  obtain ⟨y, hfy, hy1, hy2⟩ := h x hx1 (by linarith)
  have hy0 : 0 ≤ y := le_trans (mul_nonneg hc.le (by linarith)) hy1
  have hKx : (K + 1) * (x - m) * 2 < |sin θ| := by
    rw [lt_div_iff₀ (by linarith)] at hxb; linarith
  have : K * (x - m) ≤ (K + 1) * (x - m) := by nlinarith
  have h1 := abs_sub_abs_le_abs_sub (sin θ) (sin (θ + y))
  have h2 := abs_sin_sub_sin_le θ (θ + y)
  rw [show θ - (θ + y) = -y by ring, abs_neg, abs_of_nonneg hy0] at h2
  rw [hfy]
  linarith

lemma finalE (n A d C : ℝ) (hA : 0 < A) (hd : 0 < d)
    (H : ∀ x : ℝ, n < x → x < n + d → A * (x - n) ≤ C * (x - n) ^ 2) : False := by
  set e := min (d / 2) (A / (2 * (|C| + 1))) with he_def
  have he : 0 < e := by positivity
  have he1 : e ≤ d / 2 := min_le_left _ _
  have he2 : e ≤ A / (2 * (|C| + 1)) := min_le_right _ _
  have h := H (n + e) (by linarith) (by linarith)
  rw [show n + e - n = e by ring] at h
  rw [le_div_iff₀ (by positivity)] at he2
  have h3 : C * e ≤ |C| * e := mul_le_mul_of_nonneg_right (le_abs_self C) he.le
  have h4 : A * e ≤ |C| * e * e := by nlinarith
  have h5 : |C| * e * e < (|C| + 1) * e * e := by nlinarith
  have h6 : (|C| + 1) * e * e ≤ A / 2 * e := by nlinarith
  nlinarith

end OMA.Aux141666

open OMA.Aux141666 OMA.S_mo_141666 in
theorem OMA.solution : type_of% @OMA.S_mo_141666.main := by
  intro n hn
  have hn2 : 2 ≤ n + 2 := by omega
  have hc : ((n+2 : ℕ) : ℝ) = (n:ℝ) + 2 := by push_cast; ring
  have hw1 := wilson n hn
  have hw2 := wilson (n+2) hn2
  rw [hc] at hw2
  have habs : ∀ x : ℝ, |t x| = |f x| * |f (x + 2)| := fun x => by unfold t; exact abs_mul _ _
  constructor
  · rintro ⟨ht, C, δ, hδ, hb⟩
    have h0 : f n = 0 ∨ f (n+2) = 0 := by unfold t at ht; exact mul_eq_zero.mp ht
    by_contra hcon
    rcases h0 with h0 | h0
    · have hp : n.Prime := hw1.mp h0
      have hq : ¬ (n+2).Prime := fun hq => hcon ⟨hp, hq⟩
      obtain ⟨c1, d1, hc1, hd1, h1⟩ := lowerC n hn hp
      obtain ⟨c2, d2, hc2, hd2, h2⟩ := lowerD (n+2) hn2 hq
      rw [hc] at h2
      apply finalE (n:ℝ) (c1*c2) (min δ (min d1 d2)) C (mul_pos hc1 hc2)
        (lt_min hδ (lt_min hd1 hd2))
      intro x hx1 hx2
      have m1 := min_le_left δ (min d1 d2)
      have m2 := min_le_right δ (min d1 d2)
      have m3 := min_le_left d1 d2
      have m4 := min_le_right d1 d2
      have e1 := h1 x hx1 (by linarith)
      have e2 := h2 (x+2) (by linarith) (by linarith)
      have e3 := hb x hx1 (by linarith)
      calc c1*c2*(x-n) = (c1*(x-n))*c2 := by ring
        _ ≤ |f x| * |f (x+2)| := mul_le_mul e1 e2 hc2.le (abs_nonneg _)
        _ = |t x| := (habs x).symm
        _ ≤ C*(x-n)^2 := e3
    · have hq : (n+2).Prime := hw2.mp h0
      have hp : ¬ n.Prime := fun hp => hcon ⟨hp, hq⟩
      obtain ⟨c1, d1, hc1, hd1, h1⟩ := lowerD n hn hp
      obtain ⟨c2, d2, hc2, hd2, h2⟩ := lowerC (n+2) hn2 hq
      rw [hc] at h2
      apply finalE (n:ℝ) (c1*c2) (min δ (min d1 d2)) C (mul_pos hc1 hc2)
        (lt_min hδ (lt_min hd1 hd2))
      intro x hx1 hx2
      have m1 := min_le_left δ (min d1 d2)
      have m2 := min_le_right δ (min d1 d2)
      have m3 := min_le_left d1 d2
      have m4 := min_le_right d1 d2
      have e1 := h1 x hx1 (by linarith)
      have e2 := h2 (x+2) (by linarith) (by linarith)
      rw [show x + 2 - ((n:ℝ) + 2) = x - n by ring] at e2
      have e3 := hb x hx1 (by linarith)
      calc c1*c2*(x-n) = c1*(c2*(x-n)) := by ring
        _ ≤ |f x| * |f (x+2)| := mul_le_mul e1 e2 (by positivity) (abs_nonneg _)
        _ = |t x| := (habs x).symm
        _ ≤ C*(x-n)^2 := e3
  · rintro ⟨hp, hq⟩
    refine ⟨?_, ?_⟩
    · unfold t; rw [hw1.mpr hp]; simp
    · obtain ⟨K1, hK1, h1⟩ := upperB n hn hp
      obtain ⟨K2, hK2, h2⟩ := upperB (n+2) hn2 hq
      rw [hc] at h2
      refine ⟨K1*K2, 1, one_pos, fun x hx1 hx2 => ?_⟩
      have e1 := h1 x hx1 hx2
      have e2 := h2 (x+2) (by linarith) (by linarith)
      rw [show x + 2 - ((n:ℝ) + 2) = x - n by ring] at e2
      rw [habs]
      calc |f x| * |f (x+2)| ≤ (K1 * (x - n)) * (K2 * (x - n)) :=
            mul_le_mul e1 e2 (abs_nonneg _) (le_trans (abs_nonneg _) e1)
        _ = K1 * K2 * (x - n) ^ 2 := by ring
