import OMAStatements.S_mo_323327
import Mathlib

-- Problem: mo-323327
-- Upstream: https://mathoverflow.net/questions/323327
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_323327 in
theorem OMA.solution : type_of% @OMA.S_mo_323327.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T
    constructor
    · intro h
      refine ⟨T 1, fun v => ?_⟩
      have h1 := h v 1
      simp only [act, mul_one] at h1 ⊢
      rw [h1, mul_comm]
    · rintro ⟨b, hb⟩ a v
      rw [hb, hb]
      exact mul_left_comm b a v
  · intro z
    constructor
    · intro _
      exact ⟨z, rfl⟩
    · intro _ a
      refine ⟨mul_comm _ _, ?_⟩
      simp only [id, sub_self, zero_mul, mul_zero]
  · intro z
    constructor
    · intro h
      have h1 := congrArg Prod.fst (h (1, 0)).2
      have h2 : z.1 - z.2 = 0 := by simpa using h1
      exact ⟨z.1, Prod.ext rfl (sub_eq_zero.mp h2).symm⟩
    · rintro ⟨c, rfl⟩ a
      refine ⟨mul_comm _ _, ?_⟩
      have h0 : algebraMap ℂ Diag c - Prod.swap (algebraMap ℂ Diag c) = 0 :=
        sub_eq_zero.mpr rfl
      rw [h0, zero_mul, mul_zero]
  · intro D _ _ L R hL hc
    rintro ⟨P, hP, hPa⟩
    obtain ⟨b, rfl⟩ := hc P (fun c => by
      have hR : R c = algebraMap ℂ D c := R.commutes c
      rw [hR]
      exact (Algebra.commutes c P).symm)
    have h1 : b * (1, 0) = Prod.swap ((1, 0) : Diag) * b := by
      apply hL
      rw [map_mul, map_mul]
      exact hPa (1, 0)
    have h2 : b * b = 1 := by
      apply hL
      rw [map_mul, map_one]
      exact hP
    have h3 : b.1 = 0 := by simpa using congrArg Prod.fst h1
    have h4 : b.1 * b.1 = 1 := congrArg Prod.fst h2
    rw [h3, zero_mul] at h4
    exact zero_ne_one h4
