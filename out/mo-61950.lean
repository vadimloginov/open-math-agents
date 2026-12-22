import OMAStatements.S_mo_61950
import Mathlib
-- ID: mo-61950
-- UTC: 2026-12-22T13:39:11Z
-- SHA: 6513ddc718887676475f4aa85f4919722b363faf
-- Model: GPT-6

theorem OMA.solution : type_of% @OMA.S_mo_61950.main := by
  refine ⟨inferInstance, inferInstance, ?_, ⟨?_⟩, ⟨AlgHom.id ℝ ℂ⟩⟩
  · intro h
    obtain ⟨x, hx⟩ := h Complex.I
    change (x : ℂ) = Complex.I at hx
    simpa using congrArg Complex.im hx
  · intro f
    have h := congrArg f Complex.I_sq
    rw [map_pow, map_neg, map_one] at h
    exact absurd (sq_nonneg (f Complex.I)) (by rw [h]; norm_num)
