import OMAStatements.S_mo_55535
import Mathlib

-- Problem: mo-55535
-- Upstream: https://mathoverflow.net/questions/55535
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_55535

open OMA.S_mo_55535
open Real

private noncomputable abbrev fibR (k : ℕ) : ℝ := Nat.fib k

private noncomputable def ratio (k : ℕ) : ℝ := fibR (k + 1) / fibR k

private theorem fibR_add_two (k : ℕ) : fibR (k + 2) = fibR k + fibR (k + 1) := by
  simp only [fibR, Nat.fib_add_two, Nat.cast_add]

private theorem ratio_gap (k : ℕ) (hk : 0 < k) :
    |ratio (k + 1) - ratio k| = 1 / (fibR (k + 1) * fibR k) := by
  have hp : 0 < fibR k := by exact_mod_cast Nat.fib_pos.mpr hk
  have hq : 0 < fibR (k + 1) := by
    exact_mod_cast Nat.fib_pos.mpr (Nat.zero_lt_succ k)
  have hc : ∀ m : ℕ, |fibR (m + 2) * fibR m - fibR (m + 1) ^ 2| = 1 := by
    intro m
    induction m with
    | zero => norm_num [fibR, Nat.fib_two]
    | succ m ih =>
      change |fibR (m + 3) * fibR (m + 1) - fibR (m + 2) ^ 2| = 1
      rw [show fibR (m + 3) * fibR (m + 1) - fibR (m + 2) ^ 2 =
        -(fibR (m + 2) * fibR m - fibR (m + 1) ^ 2) by
          rw [fibR_add_two (m + 1)]
          linear_combination -fibR (m + 2) * fibR_add_two m, abs_neg, ih]
  unfold ratio
  rw [div_sub_div _ _ hq.ne' hp.ne', abs_div, abs_of_pos (mul_pos hq hp)]
  simpa only [pow_two] using congrArg (fun x : ℝ => x / (fibR (k + 1) * fibR k)) (hc k)

private theorem rounding (m : ℕ) (hm : 0 < m) :
    nint (fibR m * goldenRatio + 1 / 2) =
      (Nat.fib (m + 1) : ℤ) + if 0 < goldenConj ^ m then 0 else 1 := by
  have herr := fib_succ_sub_goldenRatio_mul_fib m
  have habs : |goldenConj ^ m| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) (by
      rw [abs_of_neg goldenConj_neg]
      linarith [neg_one_lt_goldenConj]) hm.ne'
  obtain ⟨hl, hu⟩ := abs_lt.mp habs
  unfold nint
  split_ifs with hs
  · rw [add_zero, Int.floor_eq_iff, Int.cast_natCast]
    constructor <;> linarith
  · rw [Int.floor_eq_iff, Int.cast_add, Int.cast_natCast, Int.cast_one]
    have hs' := le_of_not_gt hs
    constructor <;> linarith

private theorem candidates (k n : ℕ) (hk : 0 < k) (hj : Nat.fib (k + 2) ≤ n) :
    (goldenConj ^ (k + 1) < 0 → ratio k ∈ upperSet n goldenRatio (1 / 2)) ∧
    (0 < goldenConj ^ (k + 1) → ratio k ∈ lowerSet n goldenRatio (1 / 2)) := by
  have hi : 1 ≤ Nat.fib (k + 1) := Nat.fib_pos.mpr (Nat.zero_lt_succ k)
  have hij := Nat.fib_lt_fib_succ (n := k + 1) (by omega)
  have hd : fibR (k + 2) - fibR (k + 1) = fibR k := by rw [fibR_add_two, add_sub_cancel_right]
  have hr : fibR (k + 3) - fibR (k + 2) = fibR (k + 1) := by
    rw [fibR_add_two (k + 1), add_sub_cancel_right]
  constructor
  · intro hs
    have ht : 0 < goldenConj ^ (k + 2) := by
      rw [pow_succ]
      exact mul_pos_of_neg_of_neg hs goldenConj_neg
    refine ⟨Nat.fib (k + 1), Nat.fib (k + 2), hi, hij, hj, ?_⟩
    change ratio k = (((nint (fibR (k + 2) * goldenRatio + 1 / 2) -
      nint (fibR (k + 1) * goldenRatio + 1 / 2) : ℤ) : ℝ) + 1) /
      (fibR (k + 2) - fibR (k + 1))
    rw [rounding _ (by omega), rounding _ (by omega), if_pos ht, if_neg hs.not_gt, hd, ratio]
    push_cast
    congr 1
    linarith
  · intro hs
    have ht : goldenConj ^ (k + 2) < 0 := by
      rw [pow_succ]
      exact mul_neg_of_pos_of_neg hs goldenConj_neg
    refine ⟨Nat.fib (k + 1), Nat.fib (k + 2), hi, hij, hj, ?_⟩
    change ratio k = (((nint (fibR (k + 2) * goldenRatio + 1 / 2) -
      nint (fibR (k + 1) * goldenRatio + 1 / 2) : ℤ) : ℝ) - 1) /
      (fibR (k + 2) - fibR (k + 1))
    rw [rounding _ (by omega), rounding _ (by omega), if_neg ht.not_gt, if_pos hs, hd, ratio]
    push_cast
    congr 1
    linarith

private theorem f_le_sub {n : ℕ} {a b u l : ℝ}
    (hu : u ∈ upperSet n a b) (hl : l ∈ lowerSet n a b) : f n a b ≤ u - l := by
  have hround (i : ℕ) :
      ((nint (i * a + b) : ℤ) : ℝ) ≤ i * a + b + 1 / 2 ∧
      i * a + b + 1 / 2 < ((nint (i * a + b) : ℤ) : ℝ) + 1 :=
    ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  have hb : BddBelow (upperSet n a b) := by
    refine ⟨a, ?_⟩
    rintro x ⟨i, j, _, hij, _, rfl⟩
    have hp : 0 < (j : ℝ) - i := sub_pos.mpr (by exact_mod_cast hij)
    rw [le_div_iff₀ hp, Int.cast_sub]
    linarith [(hround j).2, (hround i).1]
  have ha : BddAbove (lowerSet n a b) := by
    refine ⟨a, ?_⟩
    rintro x ⟨i, j, _, hij, _, rfl⟩
    have hp : 0 < (j : ℝ) - i := sub_pos.mpr (by exact_mod_cast hij)
    rw [div_le_iff₀ hp, Int.cast_sub]
    linarith [(hround j).1, (hround i).2]
  exact sub_le_sub (csInf_le hb hu) (le_csSup ha hl)

private theorem fib_double (k : ℕ) (hk : 0 < k) : Nat.fib (k + 1) ≤ 2 * Nat.fib k := by
  cases k with
  | zero => omega
  | succ k =>
    rw [show k.succ + 1 = k + 2 by rfl, Nat.fib_add_two]
    have h := Nat.fib_le_fib_succ (n := k)
    omega

private theorem choose_fib (n : ℕ) (hn : 3 ≤ n) :
    ∃ k : ℕ, 0 < k ∧ Nat.fib (k + 3) ≤ n ∧ n < Nat.fib (k + 4) := by
  have hex : ∃ k : ℕ, n < Nat.fib (k + 4) :=
    ⟨n + 1, (show n < n + 1 + 4 by omega).trans_le (Nat.le_fib_self (by omega))⟩
  let k := Nat.find hex
  have hkn : n < Nat.fib (k + 4) := Nat.find_spec hex
  have hk : 0 < k := by
    by_contra h
    have hz : k = 0 := by omega
    rw [hz] at hkn
    norm_num [Nat.fib_add_two, Nat.fib_two] at hkn
    omega
  have hmin : ¬ n < Nat.fib ((k - 1) + 4) := Nat.find_min hex (by change k - 1 < k; omega)
  have heq : k - 1 + 4 = k + 3 := by omega
  rw [heq] at hmin
  exact ⟨k, hk, le_of_not_gt hmin, hkn⟩

private theorem small_case (a b : ℝ) : f 2 a b ≤ 2 := by
  let d : ℝ := (nint (2 * a + b) - nint (1 * a + b) : ℤ)
  have hu : d + 1 ∈ upperSet 2 a b := by
    refine ⟨1, 2, by decide, by decide, le_rfl, ?_⟩
    norm_num [d]
  have hl : d - 1 ∈ lowerSet 2 a b := by
    refine ⟨1, 2, by decide, by decide, le_rfl, ?_⟩
    norm_num [d]
  linarith [f_le_sub hu hl]

theorem bound (n : ℕ) (hn : 2 ≤ n) : f n goldenRatio (1 / 2) ≤ 256 / (n : ℝ) ^ 2 := by
  by_cases hn' : 3 ≤ n
  · obtain ⟨k, hk, hj, hkn⟩ := choose_fib n hn'
    have hpair := candidates k n hk ((Nat.fib_mono (by omega : k + 2 ≤ k + 3)).trans hj)
    have hnext := candidates (k + 1) n (by omega) hj
    have hgap : f n goldenRatio (1 / 2) ≤ |ratio (k + 1) - ratio k| := by
      rcases lt_or_gt_of_ne (pow_ne_zero (k + 1) goldenConj_ne_zero) with hs | hs
      · have ht : 0 < goldenConj ^ (k + 1 + 1) := by
          rw [pow_succ]
          exact mul_pos_of_neg_of_neg hs goldenConj_neg
        apply (f_le_sub (hpair.1 hs) (hnext.2 ht)).trans
        simpa only [neg_sub] using neg_le_abs (ratio (k + 1) - ratio k)
      · have ht : goldenConj ^ (k + 1 + 1) < 0 := by
          rw [pow_succ]
          exact mul_neg_of_pos_of_neg hs goldenConj_neg
        exact (f_le_sub (hnext.1 ht) (hpair.2 hs)).trans (le_abs_self _)
    have hscale : n ≤ 16 * Nat.fib k := by
      have h₀ := fib_double k hk
      have h₁ : Nat.fib (k + 2) ≤ 2 * Nat.fib (k + 1) :=
        fib_double (k + 1) (by omega)
      have h₂ : Nat.fib (k + 3) ≤ 2 * Nat.fib (k + 2) :=
        fib_double (k + 2) (by omega)
      have h₃ : Nat.fib (k + 4) ≤ 2 * Nat.fib (k + 3) :=
        fib_double (k + 3) (by omega)
      omega
    have hp : 0 < fibR k := by exact_mod_cast Nat.fib_pos.mpr hk
    have hq : fibR k ≤ fibR (k + 1) := by exact_mod_cast Nat.fib_le_fib_succ (n := k)
    have hq' := hp.trans_le hq
    have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hsR : (n : ℝ) ≤ 16 * fibR k := by exact_mod_cast hscale
    rw [ratio_gap k hk] at hgap
    apply hgap.trans
    rw [div_le_div_iff₀ (mul_pos hq' hp) (sq_pos_of_pos hnR), one_mul]
    calc
      (n : ℝ) ^ 2 ≤ (16 * fibR k) ^ 2 := by gcongr
      _ = 256 * (fibR k * fibR k) := by ring
      _ ≤ 256 * (fibR (k + 1) * fibR k) := by gcongr
  · have heq : n = 2 := by omega
    subst n
    exact (small_case _ _).trans (by norm_num)

end OMA.Aux_mo_55535

theorem OMA.solution : type_of% @OMA.S_mo_55535.main := by
  exact ⟨256, by norm_num, OMA.Aux_mo_55535.bound⟩
