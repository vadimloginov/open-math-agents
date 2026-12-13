import OMAStatements.S_mo_343816
import Mathlib

-- Problem: mo-343816
-- Upstream: https://mathoverflow.net/questions/343816
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_343816

theorem OMA.solution : type_of% @OMA.S_mo_343816.main := by
  refine ⟨⟨(0, 0, 0), by simp [solidCone]⟩, ?_, ?_⟩
  · rintro ⟨x, y, z⟩ ⟨hz, hp⟩ ⟨u, v, w⟩ ⟨hw, hq⟩ a b ha hb hab
    simp only [solidCone, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at *
    have h := norm_add_le (a • (⟨x, y⟩ : ℂ)) (b • (⟨u, v⟩ : ℂ))
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at h
    simp only [Complex.norm_def, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul, ← sq] at h
    exact ⟨by positivity, by linarith [mul_le_mul_of_nonneg_left hp ha,
      mul_le_mul_of_nonneg_left hq hb]⟩
  · apply (isCompact_Icc (a := ((-1 : ℝ), (-1 : ℝ), (0 : ℝ))) (b := (1, 1, 1))).of_isClosed_subset
    · change IsClosed ({p : ℝ × ℝ × ℝ | 0 ≤ p.2.2} ∩
        {p | p.2.2 ≤ 1 - Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2)})
      apply IsClosed.inter <;> apply isClosed_le <;> fun_prop
    · rintro ⟨x, y, z⟩ ⟨hz, h⟩
      change 0 ≤ z at hz
      change z ≤ 1 - Real.sqrt (x ^ 2 + y ^ 2) at h
      have hs := (Real.sqrt_le_iff.mp (show Real.sqrt (x ^ 2 + y ^ 2) ≤ 1 by linarith)).2
      have hn := Real.sqrt_nonneg (x ^ 2 + y ^ 2)
      simp only [Set.mem_Icc, Prod.mk_le_mk]
      constructor <;> refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg x, sq_nonneg y]
