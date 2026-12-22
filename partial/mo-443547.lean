import OMAStatements.S_mo_443547
import Mathlib

-- ID: mo-443547
-- UTC: 2026-12-22T19:23:51Z
-- Source: 9f0ca6b3f642456d932df19048899356316b5697
-- Model: GPT-6

open OMA.S_mo_443547 MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace Pointwise

-- Missing direction: approximate a function vanishing off Ω together with its
-- weak horizontal derivatives by smooth functions compactly supported in Ω.
theorem OMA.partial_1 {n : ℕ} {Ω : Set (E n)} (hb : Bornology.IsBounded Ω)
    (ho : IsOpen Ω) (hc : ContinuousBoundary Ω) : volume (frontier Ω) = 0 := by
  have hk : IsCompact (frontier Ω) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  apply hk.measure_zero_of_nhdsWithin
  intro a ha
  obtain ⟨v,f,r,hv,hf,_,hr,h⟩ := hc a ha
  let B := Metric.ball a r
  let S := B ∩ frontier Ω
  refine ⟨S, inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds a hr)) self_mem_nhdsWithin, ?_⟩
  let g := fun x : E n => ⟪v, x - a⟫
  let p := fun x : E n => x - a - g x • v
  have hg : Continuous g := by unfold g; fun_prop
  have hp : Continuous p := by unfold p; fun_prop
  have chart : ∀ x ∈ B, x ∈ Ω ↔ f (p x) < g x := by
    intro x hx
    have hh := h (x - a) (by simpa [Metric.mem_ball, dist_eq_norm, B] using hx)
    rwa [add_sub_cancel] at hh
  have eq : ∀ x ∈ S, f (p x) = g x := by
    rintro x ⟨hx,hfx⟩
    apply le_antisymm
    · have hsub : B ∩ Ω ⊆ {y | f (p y) ≤ g y} :=
        fun y hy => ((chart y hy.1).mp hy.2).le
      exact closure_minimal hsub (isClosed_le (hf.comp hp) hg)
        (Metric.isOpen_ball.inter_closure ⟨hx, hfx.1⟩)
    · exact le_of_not_gt fun hh => hfx.2 (ho.interior_eq.symm ▸ (chart x hx).mpr hh)
  by_contra hn
  have nh := Measure.sub_mem_nhds_zero_of_addHaar_pos volume S
    (measurableSet_ball.inter isClosed_frontier.measurableSet) (pos_iff_ne_zero.mpr hn)
  obtain ⟨δ, hd, hδ⟩ := Metric.mem_nhds_iff.mp nh
  have hm : (δ / 2) • v ∈ S - S := hδ (by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, hv, mul_one, Real.norm_eq_abs,
      abs_of_pos (half_pos hd)]
    exact half_lt_self hd)
  obtain ⟨x, hx, y, hy, hxy⟩ := hm
  change x - y = (δ / 2) • v at hxy
  have hsub : x - a = y - a + (δ / 2) • v := by rw [← hxy]; abel
  have hgxy : g x = g y + δ / 2 := by
    unfold g
    rw [hsub, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv]
    ring
  have hpxy : p x = p y := by
    unfold p
    rw [hsub, hgxy, add_smul]
    abel
  have he := eq x hx
  rw [hpxy, eq y hy] at he
  linarith

theorem OMA.partial_2 {n : ℕ} {Ω : Set (E n)} (hb : Bornology.IsBounded Ω)
    (ho : IsOpen Ω) (hc : ContinuousBoundary Ω) (u : E n → ℝ) :
    (∀ᵐ x ∂volume, x ∉ Ω → u x = 0) ↔
      ∀ᵐ x ∂volume, x ∉ closure Ω → u x = 0 := by
  constructor
  · intro h
    filter_upwards [h] with x hx using fun hn => hx (fun h => hn (subset_closure h))
  · intro h
    have hn : ∀ᵐ x ∂volume, x ∉ frontier Ω := by
      exact ae_iff.mpr (by simpa using OMA.partial_1 hb ho hc)
    filter_upwards [h, hn] with x hx hnx
    exact fun h => hx fun hm => hnx ⟨hm, fun hi => h (interior_subset hi)⟩

theorem OMA.partial_3 {n m : ℕ} {Ω : Set (E n)} (ho : IsOpen Ω)
    {X : Fin m → E n → E n} {u : E n → ℝ} {D : Fin m → E n → ℝ}
    (hu : Sobolev X u D) (ht : InTestClosure Ω X u D) :
    ∀ᵐ x ∂volume, x ∉ Ω → u x = 0 := by
  let w := Ωᶜ.indicator (fun x => u x ^ 2)
  have hw : Integrable w volume := hu.1.integrable_sq.indicator ho.measurableSet.compl
  have hn : 0 ≤ w := Set.indicator_nonneg (fun x _ => sq_nonneg _)
  have hz : ∫ x, w x = 0 := by
    refine le_antisymm ?_ (integral_nonneg hn)
    by_contra! h
    obtain ⟨φ, hφ, hk, hs, he⟩ := ht _ h
    have hm : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hk
    have le : (∫ x, w x) ≤ ∫ x, (u x - φ x) ^ 2 := by
      apply integral_mono hw (hu.1.sub hm).integrable_sq
      intro x
      by_cases hx : x ∈ Ω
      · simpa [w, hx] using sq_nonneg (u x - φ x)
      · have hv : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
        simp [w, hx, hv]
    exact (not_lt_of_ge (le.trans (le_add_of_nonneg_right
      (Finset.sum_nonneg fun j _ => integral_nonneg fun x => sq_nonneg _)))) he
  filter_upwards [(integral_eq_zero_iff_of_nonneg hn hw).mp hz] with x hx
  intro hxΩ
  simpa [w, hxΩ] using hx
