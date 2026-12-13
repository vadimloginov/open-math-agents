import OMAStatements.S_mo_227647
import Mathlib

-- Problem: mo-227647
-- Upstream: https://mathoverflow.net/questions/227647
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_227647.main := by
  constructor
  · intro s hs
    constructor
    · intro c hc h
      have bound (k : ℤ) : ‖c k‖ ^ 2 ≤ |(k : ℝ)| ^ (2 * s) * ‖c k‖ ^ 2 := by
        by_cases hk : k = 0
        · simp [hk, hc]
        have ha : 1 ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
        exact le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_rpow ha (by positivity))
      have h' := Summable.of_nonneg_of_le (fun k => sq_nonneg ‖c k‖) bound h
      exact ⟨h', h'.tsum_le_tsum bound h⟩
    · refine ⟨fun k => if k = 1 then 1 else 0, by simp, ?_, ?_⟩
      · rw [tsum_eq_single (1 : ℤ) (by intro k hk; simp [hk])]
        simp
      · apply tsum_congr
        intro k
        by_cases hk : k = 1 <;> simp [hk]
  let w (k : ℤ) := 1 / (k : ℝ) ^ 2
  let P := Real.pi ^ 2 / 3
  have hp : 0 < P := by unfold P; positivity
  have hw : HasSum w P := by
    have hn : HasSum (fun n : ℕ => w n) (Real.pi ^ 2 / 6) := by
      simpa [w] using hasSum_zeta_two
    have hm : HasSum (fun n : ℕ => w (-↑n)) (Real.pi ^ 2 / 6) := by
      simpa [w] using hasSum_zeta_two
    have hsum := HasSum.of_nat_of_neg (f := w) hn hm
    rw [show Real.pi ^ 2 / 6 + Real.pi ^ 2 / 6 - w 0 = P by simp [w, P]; ring] at hsum
    exact hsum
  constructor
  · intro c hc h
    let E (k : ℤ) := (k : ℝ) ^ 2 * ‖c k‖ ^ 2
    change Summable E at h
    have bound (a b : ℝ) (k : ℤ) :
        2 * a * b * ‖c k‖ ≤ a ^ 2 * w k + b ^ 2 * E k := by
      by_cases hk : k = 0
      · simp [hk, hc, w, E]
      have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      unfold w E
      field_simp
      rw [le_div_iff₀ (sq_pos_of_ne_zero hk')]
      nlinarith only [sq_nonneg (a - b * (k : ℝ) ^ 2 * ‖c k‖)]
    have hs : Summable (fun k => ‖c k‖) := by
      apply Summable.of_nonneg_of_le (fun k => norm_nonneg _) _ (hw.summable.add h)
      intro k
      change ‖c k‖ ≤ w k + E k
      linarith [bound 1 1 k, norm_nonneg (c k)]
    refine ⟨hs, ?_⟩
    let A := ∑' k, ‖c k‖
    have hl := hs.hasSum.mul_left (2 * A * P)
    have hr := (hw.mul_left (A ^ 2)).add (h.hasSum.mul_left (P ^ 2))
    have hi := hl.summable.tsum_le_tsum (bound A P) hr.summable
    rw [hl.tsum_eq, hr.tsum_eq] at hi
    change A ^ 2 ≤ P * ∑' k, E k
    apply le_of_mul_le_mul_left _ hp
    change 2 * A * P * A ≤ A ^ 2 * P + P ^ 2 * ∑' k, E k at hi
    linarith
  · let c (k : ℤ) : ℂ := w k
    have hn (k : ℤ) : ‖c k‖ = w k := by
      simp [c, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ w k by unfold w; positivity)]
    have he (k : ℤ) : (k : ℝ) ^ 2 * ‖c k‖ ^ 2 = w k := by
      rw [hn]
      by_cases hk : k = 0
      · simp [hk, w]
      have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      unfold w
      field_simp
    refine ⟨c, by simp [c, w], ?_, ?_, ?_⟩
    · simpa only [he] using (show Summable w from hw.summable)
    · simpa only [hn, hw.tsum_eq] using hp
    · simp only [he]
      simp only [hn, hw.tsum_eq]
      exact pow_two P
