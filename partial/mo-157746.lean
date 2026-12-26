import OMAStatements.S_mo_157746
import Mathlib
-- ID: mo-157746
-- UTC: 2026-12-26T13:33:17Z
-- SHA: 392b6b2ccee8eb2b72a5a2de954f2312ebeee1a2
-- Model: GPT-6
open OMA.S_mo_157746
open scoped NNReal
-- A failure of closedness requires approximations with arbitrarily large
-- multipliers. Ruling these out generically for Navier-Stokes remains open.
theorem OMA.partial_1 {L ν : ℝ} (f : State L) (T : ℝ≥0) (N : ℕ) :
    IsClosed {u : {v : Trajectory L // IsSolution ν f v} |
      ∃ k : ℕ, k ≤ N ∧ 0 < k ∧ ∀ t : ℝ≥0, u.1 (t + (k : ℝ≥0) * T) = u.1 t} := by
  let X := {v : Trajectory L // IsSolution ν f v}
  let P := fun (k : ℕ) (u : X) (t : ℝ≥0) => u.1 (t + (k : ℝ≥0) * T) = u.1 t
  have hc : ∀ k : ℕ, IsClosed {u : X | ∀ t, P k u t} := by
    intro k
    simp only [Set.setOf_forall]
    have ev (s : ℝ≥0) : Continuous (fun u : X => u.1 s) := by
      unfold X
      exact (continuous_eval_const s).comp continuous_subtype_val
    exact isClosed_iInter fun t => isClosed_eq (ev (t + k * T)) (ev t)
  have h := (Set.finite_Ioc 0 N).isClosed_biUnion (fun k _ => hc k)
  convert h using 1
  ext u
  simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_Ioc, P, exists_prop]
  constructor
  · rintro ⟨k, a, b, c⟩
    exact ⟨k, ⟨b, a⟩, c⟩
  · rintro ⟨k, ⟨a, b⟩, c⟩
    exact ⟨k, b, a, c⟩

#print axioms OMA.partial_1
