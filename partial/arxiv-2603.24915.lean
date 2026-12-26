import OMAStatements.S_arxiv_2603_24915
import Mathlib
-- ID: arxiv-2603.24915
-- UTC: 2026-12-26T12:16:13Z
-- SHA: 244683e63c9f51d373e2676af389f06b4cd5d0b9
-- Model: GPT-6
-- A is the sieve count through cutoff n, normalized by x/log x.
-- Still needed: finite sieve densities, convergence to the stated constant,
-- a uniform large-prime tail bound, and finiteness when the constant vanishes.
open Filter WeierstrassCurve OMA.S_arxiv_2603_24915
open scoped Topology
theorem OMA.partial_1 (E F : WeierstrassCurve ℚ)
    (A : ℕ → ℝ → ℝ) (c : ℕ → ℝ)
    (hc : Tendsto c atTop (𝓝 (coprimalityConstant E F)))
    (ha : ∀ n, Tendsto (A n) atTop (𝓝 (c n)))
    (ht : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ᶠ x in atTop,
      |A n x - primeCount E F x / (x / Real.log x)| < ε) :
    0 ≤ coprimalityConstant E F ∧
    (0 < coprimalityConstant E F →
      Tendsto (fun x => primeCount E F x / (coprimalityConstant E F * (x / Real.log x)))
        atTop (𝓝 1)) := by
  have h : Tendsto (fun x => primeCount E F x / (x / Real.log x))
      atTop (𝓝 (coprimalityConstant E F)) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    have hp : 0 < ε / 3 := by positivity
    obtain ⟨n, hn, ht'⟩ := ((Metric.tendsto_nhds.mp hc _ hp).and (ht _ hp)).exists
    filter_upwards [Metric.tendsto_nhds.mp (ha n) _ hp, ht'] with x hx hy
    rw [Real.dist_eq, abs_lt] at hn hx ⊢
    rw [abs_lt] at hy
    constructor <;> linarith
  constructor
  · apply ge_of_tendsto h
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have := Real.log_pos hx
    unfold primeCount
    positivity
  · intro hp
    have hd := h.div_const (coprimalityConstant E F)
    rw [div_self hp.ne'] at hd
    simpa only [← div_mul_eq_div_div, mul_comm] using hd
#print axioms OMA.partial_1
