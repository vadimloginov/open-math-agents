import OMAStatements.S_three_qubit_magic_purity_threshold
import Mathlib
-- ID: three-qubit-magic-purity-threshold
-- UTC: 2026-12-23T17:46:42Z
-- SHA: 0f7d119514e1a2536ff2586a88cbc929ae35a45a
-- Model: GPT-6
open OMA.S_three_qubit_magic_purity_threshold
open Matrix Unitary
open scoped ComplexOrder

-- The remaining problem is inclusion of the exact purity shell in the polytope.
theorem OMA.partial_1 (A : Matrix (Fin 8) (Fin 8) ℂ)
    (h : A.IsHermitian) (ht : A.trace = 1)
    (hp : (A ^ 2).trace.re ≤ 2 / 15) : A.PosDef := by
  have hs : ∑ i, h.eigenvalues i = 1 := by
    rw [h.trace_eq_sum_eigenvalues] at ht
    simpa using congrArg Complex.re ht
  have hq : (A ^ 2).trace.re = ∑ i, h.eigenvalues i ^ 2 := by
    conv_lhs =>
      rw [h.spectral_theorem, ← map_pow, conjStarAlgAut_apply, trace_mul_cycle,
        coe_star_mul_self, one_mul, diagonal_pow, trace_diagonal]
    simp [pow_two]
  rw [hq] at hp
  have hb : ∑ i, (h.eigenvalues i - 1 / 8) ^ 2 ≤ 1 / 120 := by
    simp_rw [show ∀ x : ℝ, (x - 1 / 8) ^ 2 = x ^ 2 - x / 4 + 1 / 64 by intro x; ring]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, hs]
    norm_num
    linarith
  rw [h.posDef_iff_eigenvalues_pos]
  intro i
  have hi := (Finset.single_le_sum (f := fun j => (h.eigenvalues j - 1 / 8) ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans hb
  nlinarith [sq_nonneg (h.eigenvalues i)]

theorem OMA.partial_2
    (shell : ∀ B : Matrix (Fin 8) (Fin 8) ℂ, IsDensityMatrix B →
      (B ^ 2).trace.re = 2 / 15 → B ∈ stabPolytope)
    (A : Matrix (Fin 8) (Fin 8) ℂ) (h : A.IsHermitian) (ht : A.trace = 1)
    (hp : (A ^ 2).trace.re ≤ 2 / 15) : A ∈ stabPolytope := by
  rcases hp.eq_or_lt with he | hl
  · exact shell A ⟨h, (OMA.partial_1 A h ht hp).posSemidef, ht⟩ he
  let Z : Matrix (Fin 8) (Fin 8) ℂ := single 0 0 1 - single 1 1 1
  have hz : Z.IsHermitian := by simp [IsHermitian, Z]
  let d := (A 0 0).re - (A 1 1).re
  let p := (A ^ 2).trace.re
  have step (t : ℝ) (e : p + 2 * t * d + 2 * t ^ 2 = 2 / 15) :
      A + t • Z ∈ stabPolytope := by
    have hh := h.add (hz.smul (k := t) (by simp [IsSelfAdjoint]))
    have tr : (A + t • Z).trace = 1 := by simp [Z, ht]
    have eq : ((A + t • Z) ^ 2).trace.re = 2 / 15 := by
      rw [← e]
      simp only [p, d, pow_two, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
        trace_add, trace_smul, Z, sub_mul, mul_sub, trace_sub, trace_single_mul,
        trace_mul_single, single_apply, Complex.add_re, Complex.sub_re, Complex.real_smul]
      norm_num
      ring
    exact shell _ ⟨hh, (OMA.partial_1 _ hh tr eq.le).posSemidef, tr⟩ eq
  let r := Real.sqrt (d ^ 2 + 2 * (2 / 15 - p))
  change p < 2 / 15 at hl
  have hr : r ^ 2 = d ^ 2 + 2 * (2 / 15 - p) :=
    Real.sq_sqrt (by nlinarith [sq_nonneg d])
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  let a := (r - d) / 2
  let b := (r + d) / 2
  have ha : 0 < a := by unfold a; nlinarith
  have hb : 0 < b := by unfold b; nlinarith
  have ha' := step a (by unfold a; nlinarith)
  have hb' := step (-b) (by unfold b; nlinarith)
  have hab : 0 < a + b := by positivity
  have hw : b / (a + b) + a / (a + b) = 1 := by field_simp; ring
  have hw' : b / (a + b) * a + a / (a + b) * -b = 0 := by field_simp; ring
  have hc := (convex_convexHull ℝ stabilizerProjectors) ha' hb'
    (by positivity : 0 ≤ b / (a + b)) (by positivity : 0 ≤ a / (a + b)) hw
  rw [smul_add, smul_add, smul_smul, smul_smul, add_add_add_comm,
    ← add_smul, ← add_smul, hw, hw', one_smul, zero_smul, add_zero] at hc
  exact hc
