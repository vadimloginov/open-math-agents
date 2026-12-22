import OMAStatements.S_mo_503553
import Mathlib
-- ID: mo-503553
-- UTC: 2026-12-22T11:24:15Z
-- SHA: d959f5270f12c8297afe06fd916d116b4ee21d90
-- Model: GPT-6
-- In dimension four one primitive suffices for all Fourier coefficients.
-- Still needed: exactness of the alternating curvature trace from the
-- geometric hypotheses, and the higher-dimensional cases.

open scoped ContDiff
open OMA.S_mo_503553

theorem OMA.partial_1 {m : ℕ} (R : E m → E m → EndE m) (n : ℕ) (v : ℕ → E m) :
    witTensor R 1 n v = (eisenstein 1 n : ℝ) / 2 * tracePower R 1 v := by
  rw [witTensor]
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, tsub_zero]
  rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (Nat.lt_succ_self n))]
  · rw [witTensor]
    norm_num
  · intro t ht hne
    have h : n - t ≠ 0 := by simp at ht; omega
    rw [witTensor]
    simp [h]

theorem OMA.partial_2 {m : ℕ} (M : Set (E m)) (P : E m → EndE m)
    (B : E m → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E m) ℝ)
    (hb : ContDiff ℝ ∞ B)
    (he : ∀ x ∈ M, ∀ v : Fin 4 → E m, (∀ i, P x (v i) = v i) →
      alt 4 (tracePower (curvature P x) 1) v =
      alt 4 (fun w => fderiv ℝ B x (w 0) (fun i => w (i.val + 1))) v) :
    VanishingWittenGenus 1 M P := by
  intro n
  let c := (eisenstein 1 n : ℝ) / 2
  refine ⟨c • B, contDiff_const.smul hb, ?_⟩
  intro x hx v hv
  have h := congrArg (fun z : ℝ => c * z) (he x hx v hv)
  rw [fderiv_const_smul (hb.differentiable (by simp) x)]
  simpa only [alt, OMA.partial_1, Finset.mul_sum, smul_apply, Nat.mul_one, Nat.one_mul,
    smul_eq_mul, zsmul_eq_mul, Int.cast_mul,
    mul_left_comm, mul_assoc, mul_comm, c] using! h

#print axioms OMA.partial_1
#print axioms OMA.partial_2
