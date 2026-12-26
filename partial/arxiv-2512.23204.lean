import OMAStatements.S_arxiv_2512_23204
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic
-- ID: arxiv-2512.23204
-- UTC: 2026-12-26T19:20:08Z
-- SHA: c7194ecfb791337d99b106191a03e4b873501c6c
-- Model: GPT-6
-- Still needed: construct the lower-count example and establish uniform
-- counting estimates for every exponent strictly below two.
open OMA.S_arxiv_2512_23204 Filter Topology
open scoped ContDiff

theorem OMA.partial_1 {n : ℕ} {U X : Set (Domain n)} {f : Domain n → Values}
    (hu : IsOpen U) (hx : IsOpen X) (hne : X.Nonempty)
    (hc : IsCompact (closure X)) (hs : closure X ⊆ U) (hf : ContDiffOn ℝ ∞ f U)
    (hk : ∀ x ∈ U, ∀ θ : Values, (∑ i : Fin 2, (θ i) ^ 2) = 1 →
      (hessian f x θ).det ≠ 0)
    {c : ℝ} (hp : 0 < c)
    (hl : ∃ᶠ Q : ℕ in atTop, ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
      c * (Q : ℝ) ^ ((n : ℝ) - 1) ≤ (rationalCount (graph X f) Q δ : ℝ)) :
    ∀ e : ℝ, AdmissibleExponent n e → e ≤ 2 := by
  intro e he
  by_contra! h
  obtain ⟨C, _, hC⟩ := he U X f hu hx hne hc hs hf hk
  have ht : Tendsto (fun Q : ℕ => (Q : ℝ) ^ (e - 2)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr h)).comp tendsto_natCast_atTop_atTop
  obtain ⟨Q, hQ, h1, hb⟩ := (hl.and_eventually
    ((eventually_ge_atTop 1).and (ht.eventually (eventually_gt_atTop (C / c))))).exists
  have hq : (0 : ℝ) < Q := by exact_mod_cast h1
  have hh : c * (Q : ℝ) ^ ((n : ℝ) - 1) ≤ C * (Q : ℝ) ^ ((n : ℝ) + 1 - e) := by
    have H : Tendsto (fun δ : ℝ => C * (δ ^ 2 * (Q : ℝ) ^ (n + 1) +
        (Q : ℝ) ^ ((n : ℝ) + 1 - e))) (𝓝[>] 0)
        (𝓝 (C * ((0 : ℝ) ^ 2 * (Q : ℝ) ^ (n + 1) + (Q : ℝ) ^ ((n : ℝ) + 1 - e)))) :=
      (show Continuous (fun δ : ℝ => C * (δ ^ 2 * (Q : ℝ) ^ (n + 1) +
        (Q : ℝ) ^ ((n : ℝ) + 1 - e))) by fun_prop).continuousWithinAt
    simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add] at H
    apply ge_of_tendsto H
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))] with δ hd hd'
    exact (hQ δ hd hd').trans (hC Q δ h1 hd hd')
  have H := mul_lt_mul_of_pos_right ((div_lt_iff₀ hp).mp hb)
    (Real.rpow_pos_of_pos hq ((n : ℝ) + 1 - e))
  rw [mul_comm _ c, mul_assoc c, ← Real.rpow_add hq,
      show e - 2 + ((n : ℝ) + 1 - e) = (n : ℝ) - 1 by ring] at H
  exact (not_lt_of_ge hh) H
