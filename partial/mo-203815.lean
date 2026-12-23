import OMAStatements.S_mo_203815
import Mathlib

-- ID: mo-203815
-- UTC: 2026-12-23T00:08:13Z
-- Source: 2fda0b3d2742fe22b779daae02a3a1615465b380
-- Model: GPT-6
-- Existence with logarithmic growth, uniqueness on overlaps and local
-- boundedness of the critical norm still require PDE estimates.
open MeasureTheory Filter Set OMA.S_mo_203815
open scoped Topology ContDiff FourierTransform

theorem OMA.partial_1 {n : ℕ} {s a b : ℝ} {f : E n → ℂ}
    (ha : HasHomSobolevNorm n s f a) (hb : HasHomSobolevNorm n s f b) : a = b := by
  obtain ⟨g, hg, _, rfl⟩ := ha
  obtain ⟨h, hh, _, rfl⟩ := hb
  have eq : g =ᵐ[volume] h := by
    apply ae_eq_of_integral_contDiff_smul_eq
      (hg.2.1.locallyIntegrable (by norm_num)) (hh.2.1.locallyIntegrable (by norm_num))
    intro ψ hd hc
    have cs : HasCompactSupport (Complex.ofRealCLM ∘ ψ) := hc.comp_left rfl
    let φ := cs.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hd)
    have H := (hg.2.2 φ).symm.trans (hh.2.2 φ)
    change (∫ x, g x * (ψ x : ℂ)) = ∫ x, h x * (ψ x : ℂ) at H
    simpa only [Complex.real_smul, mul_comm] using H
  apply congrArg Real.sqrt
  apply integral_congr_ae
  filter_upwards [eq] with x hx
  simp only [hx]

theorem OMA.partial_2 {n : ℕ} {p s T α : ℝ} {u₀ : E n → ℂ} {u : ℝ → E n → ℂ}
    (ha : 0 < α)
    (growth : ∀ᶠ t in 𝓝[<] T, ∃ a : ℝ, HasHomSobolevNorm n s (u t) a ∧
      |Real.log (T - t)| ^ α ≤ a)
    (uniq : ∀ T' : ℝ, T < T' → ∀ v, IsFocusingNLSSolution n p s T' u₀ v →
      ∀ᶠ t in 𝓝[<] T, u t = v t)
    (bound : ∀ T' : ℝ, T < T' → ∀ v, IsFocusingNLSSolution n p s T' u₀ v →
      ∃ M : ℝ, ∀ᶠ t in 𝓝[<] T, ∃ b : ℝ, HasHomSobolevNorm n s (v t) b ∧ b ≤ M) :
    ∀ T' : ℝ, T < T' → ¬ ∃ v, IsFocusingNLSSolution n p s T' u₀ v := by
  rintro T' ht ⟨v,hv⟩
  obtain ⟨M,hM⟩ := bound T' ht v hv
  have sub : Tendsto (fun t => T - t) (𝓝[<] T) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (tendsto_const_nhds (x := T)).sub
        (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Iio T) (a := T)))
    · filter_upwards [self_mem_nhdsWithin] with t ht'
      exact mem_Ioi.mpr (sub_pos.mpr (mem_Iio.mp ht'))
  have div : Tendsto (fun t => |Real.log (T - t)| ^ α) (𝓝[<] T) atTop :=
    (tendsto_rpow_atTop ha).comp (tendsto_abs_atBot_atTop.comp
      (Real.tendsto_log_nhdsGT_zero.comp sub))
  obtain ⟨t, ⟨a,ha',hl⟩, ⟨b,hb,hu⟩, he, hgt⟩ :=
    (growth.and (hM.and ((uniq T' ht v hv).and (div.eventually (eventually_gt_atTop M))))).exists
  rw [← he] at hb
  exact (not_lt_of_ge (hl.trans ((OMA.partial_1 ha' hb).le.trans hu))) hgt
