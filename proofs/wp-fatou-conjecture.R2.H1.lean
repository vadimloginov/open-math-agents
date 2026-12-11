import OMAReductions.R_wp_fatou_conjecture_R2
import Mathlib

-- Step wp-fatou-conjecture.R2.H1: hypothesis H1 of reduction wp-fatou-conjecture.R2 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open part of the conjecture is density. The statement keeps both, as the source does.
open Filter Topology Bornology
open OMA.S_wp_fatou_conjecture


namespace OMA.AuxStep

open OMA.S_wp_fatou_conjecture
open Filter Topology Bornology

lemma cont_iter (n : ℕ) : Continuous (fun q : ℂ × ℂ => (quadMap q.1)^[n] q.2) := by
  induction n with
  | zero => simpa using continuous_snd
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    show Continuous fun q : ℂ × ℂ => ((quadMap q.1)^[n] q.2) ^ 2 + q.1
    exact (ih.pow 2).add continuous_fst

lemma hasDerivAt_quad (c w : ℂ) : HasDerivAt (quadMap c) (2 * w) w := by
  show HasDerivAt (fun x => x ^ 2 + c) (2 * w) w
  simpa using (hasDerivAt_pow 2 w).add_const c

lemma hasDerivAt_iter (c z : ℂ) (n : ℕ) :
    HasDerivAt (quadMap c)^[n] (∏ i ∈ Finset.range n, 2 * (quadMap c)^[i] z) z := by
  induction n with
  | zero => simpa using hasDerivAt_id z
  | succ n ih =>
    rw [Function.iterate_succ', Finset.prod_range_succ]
    have := (hasDerivAt_quad c ((quadMap c)^[n] z)).comp z ih
    rw [mul_comm (2 * _) (∏ i ∈ Finset.range n, _)] at this
    exact this

lemma cont_D (p : ℕ) :
    Continuous (fun q : ℂ × ℂ => ∏ i ∈ Finset.range p, 2 * (quadMap q.1)^[i] q.2) :=
  continuous_finsetProd _ (fun i _ => continuous_const.mul (cont_iter i))

lemma cont_c (n : ℕ) (z : ℂ) : Continuous (fun c : ℂ => (quadMap c)^[n] z) :=
  (cont_iter n).comp (continuous_id.prodMk continuous_const)

end OMA.AuxStep

open OMA.S_wp_fatou_conjecture OMA.AuxStep Filter Topology Bornology

theorem OMA.solution : OMA.R_wp_fatou_conjecture_R2.H1 := by
  unfold OMA.R_wp_fatou_conjecture_R2.H1
  rw [isOpen_iff_mem_nhds]
  intro c0 hc0
  rcases hc0 with hesc | ⟨p, z0, ⟨hp, hfix, -, hder⟩, j, hconv⟩
  · rw [← tendsto_norm_atTop_iff_cobounded] at hesc
    obtain ⟨n, hn⟩ := (hesc.eventually_gt_atTop (‖c0‖ + 2)).exists
    have hU : IsOpen {c : ℂ | ‖c‖ + 2 < ‖(quadMap c)^[n] 0‖} :=
      isOpen_lt (continuous_norm.add continuous_const) (cont_c n 0).norm
    filter_upwards [hU.mem_nhds hn] with c hc
    exact Or.inl (OMA.R_wp_fatou_conjecture_R2.tendsto_cobounded_of_norm_iterate_ge (le_of_lt hc))
  · set D : ℂ × ℂ → ℂ := fun q => ∏ i ∈ Finset.range p, 2 * (quadMap q.1)^[i] q.2 with hDdef
    have hD : Continuous D := cont_D p
    have hderiv : ∀ c w, deriv (quadMap c)^[p] w = D (c, w) := fun c w =>
      (hasDerivAt_iter c w p).deriv
    have hD0 : ‖D (c0, z0)‖ < 1 := by rw [← hderiv]; exact hder
    set η : ℝ := (1 - ‖D (c0, z0)‖) / 2 with hη
    have hηpos : 0 < η := by rw [hη]; linarith
    set L : ℝ := ‖D (c0, z0)‖ + η with hL
    have hL1 : L < 1 := by rw [hL, hη]; linarith
    have hL0 : 0 ≤ L := by rw [hL]; positivity
    obtain ⟨δ, hδ, hδD⟩ := Metric.continuousAt_iff.1 hD.continuousAt η hηpos
    have hDbound : ∀ c w, dist c c0 < δ → dist w z0 ≤ δ / 2 → ‖D (c, w)‖ ≤ L := by
      intro c w hc hw
      have h1 : dist (c, w) (c0, z0) < δ := by
        rw [Prod.dist_eq]; exact max_lt hc (by simp only; linarith)
      have h2 := hδD h1
      rw [dist_eq_norm] at h2
      have h3 := norm_sub_norm_le (D (c, w)) (D (c0, z0))
      rw [hL]; linarith
    set r : ℝ := δ / 2 with hr
    have hrpos : 0 < r := by rw [hr]; linarith
    obtain ⟨k0, hk0⟩ := Metric.tendsto_atTop.1 hconv (r / 2) (by positivity)
    have hk0' := hk0 k0 le_rfl
    have hA : ∀ᶠ c in 𝓝 c0, dist ((quadMap c)^[p] z0) z0 < (1 - L) * r := by
      have ht : Tendsto (fun c => (quadMap c)^[p] z0) (𝓝 c0) (𝓝 z0) := by
        convert (cont_c p z0).tendsto c0 using 2
        exact hfix.symm
      exact Metric.tendsto_nhds.1 ht _ (by nlinarith)
    have hB : ∀ᶠ c in 𝓝 c0,
        dist ((quadMap c)^[j + p * k0] 0) ((quadMap c0)^[j + p * k0] 0) < r / 2 :=
      Metric.tendsto_nhds.1 ((cont_c (j + p * k0) 0).tendsto c0) _ (by positivity)
    filter_upwards [Metric.ball_mem_nhds c0 hδ, hA, hB] with c hc hcA hcB
    rw [Metric.mem_ball] at hc
    set g := (quadMap c)^[p] with hg
    set s := Metric.closedBall z0 r with hs
    have hgd : ∀ w, DifferentiableAt ℂ g w := fun w => (hasDerivAt_iter c w p).differentiableAt
    have hlip : ∀ x ∈ s, ∀ y ∈ s, ‖g y - g x‖ ≤ L * ‖y - x‖ := by
      intro x hx y hy
      refine (convex_closedBall z0 r).norm_image_sub_le_of_norm_deriv_le
        (fun w _ => hgd w) (fun w hw => ?_) hx hy
      rw [hderiv]
      exact hDbound c w hc (by rw [Metric.mem_closedBall] at hw; exact hw)
    have hmaps : Set.MapsTo g s s := by
      intro w hw
      have := hlip z0 (Metric.mem_closedBall_self hrpos.le) w hw
      rw [Metric.mem_closedBall] at hw ⊢
      rw [dist_eq_norm] at hw hcA ⊢
      have h4 : ‖g w - z0‖ ≤ ‖g w - g z0‖ + ‖g z0 - z0‖ := by
        calc ‖g w - z0‖ = ‖(g w - g z0) + (g z0 - z0)‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      have h5 : L * ‖w - z0‖ ≤ L * r := mul_le_mul_of_nonneg_left hw hL0
      nlinarith
    have hcontr : ContractingWith (⟨L, hL0⟩ : NNReal) (hmaps.restrict g s s) := by
      refine ⟨NNReal.coe_lt_coe.1 (show ((⟨L, hL0⟩ : NNReal) : ℝ) < ((1 : NNReal) : ℝ) from hL1), LipschitzWith.of_dist_le_mul ?_⟩
      intro x y
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      have := hlip y y.2 x x.2
      exact this
    set x := (quadMap c)^[j + p * k0] 0 with hx
    have hxs : x ∈ s := by
      rw [Metric.mem_closedBall]
      have := dist_triangle x ((quadMap c0)^[j + p * k0] 0) z0
      linarith
    obtain ⟨y, hys, hyfix, hyt, -⟩ :=
      hcontr.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hmaps hxs (edist_ne_top _ _)
    refine Or.inr ⟨p, y, ⟨hp, hyfix, hgd y, ?_⟩, j + p * k0, ?_⟩
    · rw [hderiv]
      exact lt_of_le_of_lt (hDbound c y hc (by rw [Metric.mem_closedBall] at hys; exact hys)) hL1
    · have heq : (fun k => (quadMap c)^[j + p * k0 + p * k] 0) = fun n => g^[n] x := by
        funext n
        rw [hx, hg, show j + p * k0 + p * n = p * n + (j + p * k0) by ring,
          Function.iterate_add_apply, Function.iterate_mul]
      rw [heq]; exact hyt
