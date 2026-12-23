import OMAStatements.S_arxiv_1905_00814
import Mathlib
-- ID: arxiv-1905.00814
-- UTC: 2026-12-23T01:51:25Z
-- SHA: b3aa0330df64f5a8b9ee11590eb1be4aa37ed7bb
-- Model: GPT-6
-- Local surjectivity at zero implies global surjectivity.
-- Local existence and continuous selection remain to be established.
open MeasureTheory OMA.S_arxiv_1905_00814 Filter Topology

theorem OMA.partial_1 (d : ℕ) (hd : 2 ≤ d) (p : ENNReal) [Fact (1 ≤ p)] :
    let X := EuclideanSpace ℝ (Fin d)
    let Sol := fun f : Lp ℝ p (volume : Measure X) =>
      ∃ (u : Fin d → X → ℝ) (G : Fin d → Fin d → X → ℝ),
        (∀ j, LocallyIntegrable (u j) volume) ∧
        (∀ j i, MemLp (G j i) (p * (d : ENNReal)) volume) ∧
        (∀ j i, IsWeakPartial (u j) (G j i) i) ∧
        (fun x => Matrix.det (Matrix.of fun i j => G j i x)) =ᵐ[volume] ⇑f
    (∀ᶠ f in 𝓝 0, Sol f) → ∀ f, Sol f := by
  intro X Sol h f
  have hc : Continuous (fun t : ℝ => (t ^ d) • f) :=
    (continuous_id.pow d).smul continuous_const
  have ht : Tendsto (fun t : ℝ => (t ^ d) • f) (𝓝[≠] 0) (𝓝 0) := by
    simpa [zero_pow (show d ≠ 0 by omega)] using
      (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  obtain ⟨t, hs, hne⟩ := ((ht.eventually h).and self_mem_nhdsWithin).exists
  have tn : t ≠ 0 := hne
  obtain ⟨u, G, hu, hg, hw, he⟩ := hs
  refine ⟨fun j => t⁻¹ • u j, fun j i => t⁻¹ • G j i,
    fun j => (hu j).smul _, fun j i => (hg j i).const_smul _, ?_, ?_⟩
  · intro j i φ hφ hk
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul,
      hw j i φ hφ hk, mul_neg]
  · filter_upwards [he, Lp.coeFn_smul (t ^ d) f] with x hx hy
    let A : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => G j i x
    change (t⁻¹ • A).det = f x
    have ha : A.det = t ^ d * f x := hx.trans hy
    rw [Matrix.det_smul, Fintype.card_fin, ha, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero d tn)]
