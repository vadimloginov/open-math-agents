import OMAStatements.S_mo_470949
import Mathlib

-- ID: mo-470949
-- UTC: 2026-12-22T15:00:59Z
-- Source: 144e7123f07abdc08ca4d70ec21fba7e6e93ecd0
-- Upstream: 4eaaacbd5768a5226c1422db33fd834e1d4d20d0
-- Model: GPT-6

theorem OMA.solution : type_of% @OMA.S_mo_470949.main := by
  intro α hα n
  let base (i : Fin n) (b : Bool) : ℝ := (i.val : ℝ) + 1 + if b then 1 / 2 else 0
  have bounds (i : Fin n) (b : Bool) :
      (i.val : ℝ) + 1 ≤ base i b ∧ base i b ≤ (i.val : ℝ) + 1 + 1 / 2 := by
    cases b <;> norm_num [base]
  have pos (i : Fin n) (b : Bool) : 0 < base i b :=
    lt_of_lt_of_le (by positivity) (bounds i b).1
  let s (bits : Fin n → Bool) (i : Fin n) := base i (bits i) ^ (-α)
  refine ⟨fun bits => Matrix.diagonal (s bits), s, ?_, ?_⟩
  · intro a b hab
    funext i
    have e : s a i = s b i := by
      simpa only [Matrix.diagonal_apply_eq] using
        congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i i) hab
    have h : base i (a i) = base i (b i) := by
      rcases lt_trichotomy (base i (a i)) (base i (b i)) with h | h | h
      · exact False.elim ((Real.rpow_lt_rpow_of_neg (pos i _) h (neg_neg_of_pos hα)).ne e.symm)
      · exact h
      · exact False.elim ((Real.rpow_lt_rpow_of_neg (pos i _) h (neg_neg_of_pos hα)).ne e)
    cases ha : a i <;> cases hb : b i
    · rfl
    · norm_num [base, ha, hb] at h
    · norm_num [base, ha, hb] at h
    · rfl
  · intro bits
    refine ⟨Matrix.PosSemidef.diagonal ?_, ?_, Matrix.charpoly_diagonal _, ?_⟩
    · intro i
      exact Real.rpow_nonneg (pos i _).le _
    · intro i j hij
      have step : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
        exact_mod_cast (show i.val + 1 ≤ j.val from hij)
      apply Real.rpow_lt_rpow_of_neg (pos i _) _ (neg_neg_of_pos hα)
      linarith [(bounds i (bits i)).2, (bounds j (bits j)).1]
    · intro i
      dsimp only [s]
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]
      constructor
      · apply Real.rpow_le_rpow_of_nonpos (pos i _) _ (neg_nonpos.mpr hα.le)
        linarith [(bounds i (bits i)).2, Nat.cast_nonneg (α := ℝ) i.val]
      · exact Real.rpow_le_rpow_of_nonpos (by positivity) (bounds i _).1 (neg_nonpos.mpr hα.le)
