import OMAStatements.S_mo_216289
import Mathlib

-- Problem: mo-216289
-- Upstream: https://mathoverflow.net/questions/216289
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_216289.main := by
  have rmul : ∀ a b : ℕ, OMA.S_mo_216289.root (a*b) =
      OMA.S_mo_216289.root a * OMA.S_mo_216289.root b := by
    intro a b
    unfold OMA.S_mo_216289.root; push_cast
    rw [Real.sqrt_mul (Nat.cast_nonneg _)]; push_cast; ring
  have rself : ∀ a : ℕ, OMA.S_mo_216289.root a * OMA.S_mo_216289.root a = (a : ℂ) := by
    intro a
    rw [← rmul]; unfold OMA.S_mo_216289.root; push_cast
    rw [Real.sqrt_mul_self (Nat.cast_nonneg _)]; norm_cast
  have key : ∀ (p : ℕ), 0 < p → ∀ (u : ℂ) (a : ℕ → ℂ) (n : ℕ),
      OMA.S_mo_216289.hecke p ((p:ℂ) * u) (OMA.S_mo_216289.half a) n =
        OMA.S_mo_216289.root p * OMA.S_mo_216289.half (OMA.S_mo_216289.hecke p u a) n := by
    intro p hp u a n
    simp only [OMA.S_mo_216289.hecke, OMA.S_mo_216289.half]
    by_cases h : p ∣ n
    · obtain ⟨m, rfl⟩ := h
      simp only [dvd_mul_right, if_true, Nat.mul_div_cancel_left _ hp, rmul]
      rw [← rself p]; ring
    · simp only [h, if_false, rmul]; ring
  refine ⟨fun a n => ?_, fun p hp u v => ⟨fun H => ?_, fun H a n => ?_⟩, fun p k χ lam a H n => ?_⟩
  · unfold OMA.S_mo_216289.half; rw [← mul_assoc, rself]
  · have h1 := H (fun k => if k = 1 then 1 else 0) p
    have h2 := key p hp u (fun k => if k = 1 then 1 else 0) p
    rw [← h2] at h1
    unfold OMA.S_mo_216289.hecke OMA.S_mo_216289.half at h1
    simp [Nat.div_self hp, OMA.S_mo_216289.root] at h1
    exact h1
  · subst H; exact key p hp u a n
  · have : (χ * (p:ℂ)^(k+1)) = (p:ℂ) * (χ * (p:ℂ)^k) := by ring
    rcases Nat.eq_zero_or_pos p with h0 | hp
    · subst h0; simp [OMA.S_mo_216289.hecke, OMA.S_mo_216289.half, OMA.S_mo_216289.root]
    rw [this, key p hp, OMA.S_mo_216289.half, H n, OMA.S_mo_216289.half]; ring
