import OMAStatements.S_quantum_zhang_yeung_inequality_von_neumann_entropy
import Mathlib
-- ID: quantum-zhang-yeung-inequality-von-neumann-entropy
-- UTC: 2026-12-23T20:42:21Z
-- SHA: b88d19c33c0f20c3644da71ab896427eabd1a445
-- Model: GPT-6
open OMA.S_quantum_zhang_yeung_inequality_von_neumann_entropy
-- These properties rule out the non-Hermitian branch and loss of normalization.
-- The four-party inequality between the resulting spectra remains to be proved.
theorem OMA.partial_1 {d : Fin 4 → ℕ} (X : Finset (Fin 4))
    (ρ : Matrix (Idx d) (Idx d) ℂ) (h : ρ.IsHermitian) :
    (marginal X ρ).IsHermitian := by
  classical
  ext x y : 1
  simp only [Matrix.conjTranspose_apply, marginal, star_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e : (∀ k, k ∉ X → j k = i k) ↔ (∀ k, k ∉ X → i k = j k) :=
    ⟨fun a k b => (a k b).symm, fun a k b => (a k b).symm⟩
  simp only [apply_ite star, star_zero, h.apply i j, e, and_left_comm]

theorem OMA.partial_2 {d : Fin 4 → ℕ} (X : Finset (Fin 4))
    (ρ : Matrix (Idx d) (Idx d) ℂ) : (marginal X ρ).trace = ρ.trace := by
  classical
  simp only [Matrix.trace, Matrix.diag_apply, marginal]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (fun k : X => i k)]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      apply if_neg
      rintro ⟨_, a, b⟩
      apply hj
      funext k
      by_cases hk : k ∈ X
      · exact a ⟨k, hk⟩
      · exact (b k hk).symm
    · simp
  · intro x _ hx
    refine Finset.sum_eq_zero fun j _ => if_neg fun a => hx ?_
    exact funext fun k => (a.1 k).symm
  · simp
#print axioms OMA.partial_1
#print axioms OMA.partial_2
