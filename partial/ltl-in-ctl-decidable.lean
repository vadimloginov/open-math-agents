import OMAStatements.S_ltl_in_ctl_decidable
import Mathlib

-- ID: ltl-in-ctl-decidable
-- UTC: 2026-12-24T11:08:57Z
-- SHA: 2feba92f0af4bff5b906026bf99a3b60c4c7d63d
-- Upstream: 9a1bda6c952de8cb666a7fe9e1e7f8506be4c722
-- Model: GPT-6

open OMA.S_ltl_in_ctl_decidable

-- Closure under globally. A decision test for arbitrary formulas is still missing.
theorem OMA.partial_1 (φ : LTL) (h : HasCTLEquivalent φ) :
    HasCTLEquivalent (.not (.until .tt (.not φ))) := by
  obtain ⟨ψ, hp⟩ := h
  refine ⟨.not (.eu .tt (.not ψ)), ?_⟩
  intro K s
  simp only [satA, evalLTL, evalCTL, implies_true, and_true, not_exists, not_and, not_not]
  constructor
  · intro H π hπ k
    apply (hp K (π k)).mp
    intro ρ hρ
    let σ := fun i => if i < k then π i else ρ (i - k)
    have pre (i : ℕ) (hi : i ≤ k) : σ i = π i := by
      rcases hi.eq_or_lt with rfl | lt
      · simp [σ, hρ.1]
      · simp [σ, lt]
    have path : IsPath K s σ := by
      refine ⟨(pre 0 (Nat.zero_le _)).trans hπ.1, ?_⟩
      intro i
      by_cases hi : i < k
      · rw [pre i hi.le, pre (i+1) hi]
        exact hπ.2 i
      · simpa [σ, hi, show ¬ i + 1 < k by omega,
          show i + 1 - k = i - k + 1 by omega] using hρ.2 (i-k)
    simpa [σ] using H σ path k
  · intro H π hπ k
    apply (hp K (π k)).mpr (H π hπ k) (fun i => π (i+k))
    exact ⟨by simp, fun i => by simpa [Nat.add_right_comm i 1 k] using hπ.2 (i+k)⟩
