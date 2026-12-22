import OMAStatements.S_arxiv_1909_08885
import Mathlib
-- ID: arxiv-1909.08885
-- UTC: 2026-12-22T19:57:44Z
-- SHA: 7b09cca46f42f4dff4a991c70f5e76fda93f5706
-- Model: GPT-6

open OMA.S_arxiv_1909_08885
open Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_08885.main := by
  intro n A B _ _ hB Φ _ _ h₁ h₂ t r ht hr
  let p := rho n B
  have hp : B = p * (p + (n : ℝ) - 2) := by
    have hs := Real.sq_sqrt (show 0 ≤ ((n : ℝ) - 2) ^ 2 + 4 * B by linarith)
    unfold p rho
    linarith
  have D (x : ℝ) (hx : 0 < x) :=
    (Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.ne')).mul (h₁ t x ht hx).hasDerivAt
  have E : deriv (fun x => x ^ p * Φ t x) =ᶠ[𝓝 r]
      fun x => p * x ^ (p - 1) * Φ t x + x ^ p * deriv (Φ t) x := by
    filter_upwards [lt_mem_nhds hr] with x hx using (D x hx).deriv
  have DD := ((((Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hr.ne')).const_mul p).mul
    (h₁ t r ht hr).hasDerivAt).add
    ((Real.hasDerivAt_rpow_const (p := p) (Or.inl hr.ne')).mul
      (h₂ t r ht hr).hasDerivAt)).congr_of_eventuallyEq E
  have H : radialAdjoint A B n (fun s u => u ^ p * Φ s u) t r =
      r ^ p * radialAdjoint A 0 ((n : ℝ) + 2 * p) Φ t r := by
    unfold radialAdjoint
    rw [DD.deriv, E.eq_of_nhds]
    simp only [deriv_const_mul_field', Real.rpow_sub_one hr.ne']
    rw [hp]
    field_simp
    ring
  rw [H, mul_eq_zero, or_iff_right (Real.rpow_pos_of_pos hr p).ne']
