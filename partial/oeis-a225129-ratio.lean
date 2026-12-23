import OMAStatements.S_oeis_a225129_ratio
import Mathlib

-- ID: oeis-a225129-ratio
-- UTC: 2026-12-23T01:32:43Z
-- SHA: 03d4882b336e687676012601d92d394aca05d113
-- Model: GPT-6
-- It remains to prove convergence of the unscaled ratios in the prescribed interval.
open Filter PowerSeries Finset

theorem OMA.partial_1 :
    let p := Nat.nth (fun k : ℕ => k.Prime ∧ k % 4 = 1)
    let b := fun n : ℕ => PowerSeries.coeff n (PowerSeries.mk (fun i => (p i : ℚ)))⁻¹
    let B := fun n : ℕ => (5 : ℝ) ^ (n + 1) * (b n : ℝ)
    (∀ n, (b n : ℝ) ≠ 0 ∧ B n ≠ 0) ∧
    ∀ L : ℝ, Tendsto (fun n => (b (n + 1) : ℝ) / (b n : ℝ)) atTop (nhds L) →
      Tendsto (fun n => B (n + 1) / B n) atTop (nhds (5 * L)) := by
  intro p b B
  let P := fun k : ℕ => k.Prime ∧ k % 4 = 1
  have p0 : p 0 = 5 := by
    have e : Nat.count P 5 = 0 := by decide
    exact e ▸ Nat.nth_count (p := P) (n := 5) (by decide)
  have p1 : p 1 = 13 := by
    have e : Nat.count P 13 = 1 := by decide
    exact e ▸ Nat.nth_count (p := P) (n := 13) (by decide)
  let f := PowerSeries.mk (fun i => (p i : ℚ))
  have c : constantCoeff f = 5 := by simp [f, p0]
  have aux (n : ℕ) : ∃ z : ℤ, (5 : ℚ)^(n+1) * b n = z ∧ ¬ 5 ∣ z := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero =>
        refine ⟨1, ?_, by decide⟩
        change (5 : ℚ)^1 * coeff 0 f⁻¹ = _
        rw [coeff_inv, c]
        norm_num
      | succ n =>
        have recu : b (n+1) = -(5:ℚ)⁻¹ *
            (∑ i ∈ range n, (p (n+1-i) : ℚ) * b i + 13 * b n) := by
          change coeff (n+1) f⁻¹ = _
          rw [coeff_inv, c, if_neg (by omega), ← Finset.Nat.sum_antidiagonal_swap,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, sum_range_succ]
          simp [f, p1, b]
          apply sum_congr rfl
          intro i hi
          rw [if_pos (Nat.le_of_lt (mem_range.mp hi))]
        obtain ⟨z,hz,hn⟩ := ih n (by omega)
        have tail (i : ℕ) (hi : i ∈ range n) :
            ∃ w : ℤ, (5:ℚ)^(n+1) * (p (n+1-i) * b i) = 5 * w := by
          obtain ⟨u,hu,_⟩ := ih i (by simp at hi; omega)
          refine ⟨5^(n-i-1) * (p (n+1-i) : ℤ) * u, ?_⟩
          push_cast
          rw [← hu]
          have he : (5:ℚ)^(n+1) = 5 * 5^(n-i-1) * 5^(i+1) := by
            rw [← pow_succ', ← pow_add]
            congr 1
            simp at hi
            omega
          rw [he]
          ring
        choose! w hw using tail
        refine ⟨-(5 * ∑ i ∈ range n, w i + 13*z), ?_, ?_⟩
        · have hs := Finset.sum_congr (s₁ := range n) rfl hw
          rw [← mul_sum, ← mul_sum] at hs
          push_cast
          rw [recu, pow_succ _ (n+1), ← hs, ← hz]
          ring
        · rw [dvd_neg, dvd_add_right (dvd_mul_right _ _)]
          exact fun h => hn (((show Prime (5:ℤ) by norm_num).dvd_or_dvd h).resolve_left (by decide))
  constructor
  · intro n
    obtain ⟨z,hz,hn⟩ := aux n
    have h : b n ≠ 0 := by
      intro he
      rw [he, mul_zero] at hz
      have : z = 0 := by exact_mod_cast hz.symm
      exact hn (this ▸ dvd_zero _)
    have h' : (b n : ℝ) ≠ 0 := by exact_mod_cast h
    exact ⟨h', mul_ne_zero (by positivity) h'⟩
  · intro L h
    apply (h.const_mul 5).congr'
    filter_upwards with n
    dsimp [B]
    rw [pow_succ _ (n+1)]
    field_simp
