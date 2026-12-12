import OMAStatements.S_mse_2668341
import Mathlib

-- Problem: mse-2668341
-- Upstream: 
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Filter Topology OMA.S_mse_2668341

namespace OMA.Aux_mse_2668341

variable {D : ℝ} {t : ℕ} {z : ℂ}

lemma cont (hz : z ≠ -1) : ContinuousAt (step D t) z := by
  have hn : z + 1 ≠ 0 := by simpa [eq_neg_iff_add_eq_zero] using hz
  have h : ContinuousAt (fun x : ℂ => 1 / (x + 1) ^ t) z :=
    continuousAt_const.div ((continuousAt_id.add continuousAt_const).pow t) (pow_ne_zero _ hn)
  exact Complex.equivRealProdCLM.symm.continuous.continuousAt.comp
    (((Complex.continuous_im.continuousAt.comp h).mul continuousAt_const).prodMk
      ((Complex.continuous_re.continuousAt.comp h).mul continuousAt_const))

lemma backPoint (hz : z ≠ -1)
    (ho : orbitDefined D t (step D t z))
    (he : EquicontinuousAt (fun n => (step D t)^[n]) (step D t z)) :
    orbitDefined D t z ∧ EquicontinuousAt (fun n => (step D t)^[n]) z := by
  constructor
  · intro n
    cases n with
    | zero => exact hz
    | succ n => exact ho n
  · apply Metric.equicontinuousAt_iff_right.mpr
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds z hε,
      (cont hz).tendsto.eventually (Metric.equicontinuousAt_iff_right.mp he ε hε)]
      with x hx h n
    cases n with
    | zero => exact (dist_comm z x).trans_lt hx
    | succ n => exact h n

lemma back (hz : z ≠ -1) (h : step D t z ∈ fatou D t) : z ∈ fatou D t := by
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [isOpen_ne.mem_nhds hz,
    (cont hz).tendsto (mem_interior_iff_mem_nhds.mp h)] with x hx hy
  exact backPoint hx hy.1 hy.2

lemma covers (ht : 0 < t) (hs : Real.sin D ≠ 0) (hc : Real.cos D ≠ 0)
    (hz : z ≠ -1) : 𝓝 (step D t z) ≤ map (step D t) (𝓝 z) := by
  let p := fun x : ℂ => (x + 1) ^ t
  let q := fun u : ℂ => (⟨(u⁻¹).im * Real.sin D, (u⁻¹).re * Real.cos D⟩ : ℂ)
  let r := fun y : ℂ => (⟨y.im / Real.cos D, y.re / Real.sin D⟩ : ℂ)
  have hn : z + 1 ≠ 0 := by simpa [eq_neg_iff_add_eq_zero] using hz
  have hp : map p (𝓝 z) = 𝓝 (p z) := by
    apply (((hasStrictDerivAt_id z).add_const 1).pow t).map_nhds_eq
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr ht.ne') (pow_ne_zero _ hn)) one_ne_zero
  have hr : Continuous r := by
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((Complex.continuous_im.div_const (Real.cos D)).prodMk
        (Complex.continuous_re.div_const (Real.sin D)))
  have he : r (q (p z)) = (p z)⁻¹ := by
    apply Complex.ext <;> simp [r, q, hs, hc]
  have hi : ContinuousAt (fun y => (r y)⁻¹) (q (p z)) :=
    hr.continuousAt.inv₀ (by rw [he]; exact inv_ne_zero (pow_ne_zero _ hn))
  have hf : step D t = q ∘ p := by funext x; simp [step, q, p]
  rw [hf, ← map_map, hp, Function.comp_apply]
  intro s h
  have hh : ∀ᶠ u in 𝓝 (p z), q u ∈ s := h
  rw [← inv_inv (p z), ← he] at hh
  filter_upwards [hi.tendsto.eventually hh] with y hy
  have eq : q (r y)⁻¹ = y := by apply Complex.ext <;> simp [q, r, hs, hc]
  rwa [eq] at hy

lemma forward (ht : 0 < t) (hs : Real.sin D ≠ 0) (hc : Real.cos D ≠ 0)
    (hz : z ≠ -1) (h : z ∈ fatou D t) : step D t z ∈ fatou D t := by
  apply mem_interior_iff_mem_nhds.mpr
  apply covers ht hs hc hz
  change ∀ᶠ x in 𝓝 z, orbitDefined D t (step D t x) ∧
    EquicontinuousAt (fun n => (step D t)^[n]) (step D t x)
  filter_upwards [mem_interior_iff_mem_nhds.mp h] with x hx
  have ho : orbitDefined D t x := hx.1
  refine ⟨fun n => ho (n+1), Metric.equicontinuousAt_iff_right.mpr ?_⟩
  intro ε hε
  apply Eventually.filter_mono (covers ht hs hc (show x ≠ -1 from ho 0))
  apply eventually_map.mpr
  filter_upwards [Metric.equicontinuousAt_iff_right.mp hx.2 ε hε] with y hy n
  exact hy (n+1)

lemma axis (x : ℂ) : (step 0 1 x).re = 0 := by simp [step]

lemma bound {x : ℂ} (hx : x.re = 0) : 1 ≤ ‖x + 1‖ := by
  simpa [hx] using Complex.abs_re_le_norm (x + 1)

lemma shrink {x y : ℂ} (hx : x.re = 0) (hy : y.re = 0) :
    dist (step 0 1 x) (step 0 1 y) ≤ dist x y := by
  have he : step 0 1 x - step 0 1 y =
      (((x + 1)⁻¹ - (y + 1)⁻¹).re : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [step]
  rw [Complex.dist_eq, he, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  apply (Complex.abs_re_le_norm _).trans
  rw [inv_sub_inv (norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (bound hx)))
    (norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (bound hy))), norm_div, norm_mul,
    add_sub_add_right_eq_sub, dist_comm, Complex.dist_eq]
  exact div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le (bound hx) (bound hy))

lemma axisIter (x : ℂ) (hx : x.re = 0) (n : ℕ) : ((step 0 1)^[n] x).re = 0 := by
  cases n with
  | zero => exact hx
  | succ n => rw [Function.iterate_succ_apply']; exact axis _

lemma special : fatou 0 1 = ({(-1 : ℂ)} : Set ℂ)ᶜ := by
  apply Set.Subset.antisymm
  · intro x hx
    exact (show orbitDefined 0 1 x from (interior_subset hx).1) 0
  · apply interior_maximal _ isClosed_singleton.isOpen_compl
    intro x hx
    apply backPoint hx
    · intro n hn
      have h := axisIter _ (axis x) n
      simp [hn] at h
    · apply Metric.equicontinuousAt_iff_right.mpr
      intro ε hε
      filter_upwards [Metric.ball_mem_nhds (step 0 1 x) hε,
        (cont (D := 0) (t := 1) (show step 0 1 x ≠ -1 by
          intro e
          have h := axis x
          simp [e] at h)).tendsto (Metric.ball_mem_nhds _ hε)] with y hy h n
      cases n with
      | zero => exact (dist_comm _ _).trans_lt hy
      | succ n =>
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
        induction n with
        | zero => exact (dist_comm _ _).trans_lt h
        | succ n ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          exact lt_of_le_of_lt (shrink (axisIter _ (axis _) n) (axisIter _ (axis _) n)) ih

lemma path {g : ℂ → OnePoint ℂ} (hg : ContinuousAt g (-1))
    (hf : ∀ z : ℂ, z ≠ -1 → g z = (step 0 1 z : OnePoint ℂ)) (a : ℝ) :
    g (-1) = ((⟨0, a⟩ : ℂ) : OnePoint ℂ) := by
  let w := fun u : ℝ => (⟨a, u⟩ : ℂ)
  have hw : Tendsto w atTop (Bornology.cobounded ℂ) :=
    tendsto_norm_atTop_iff_cobounded.mp
      (tendsto_atTop_mono (fun u => (le_abs_self u).trans (Complex.abs_im_le_norm (w u)))
        tendsto_id)
  have hp : Tendsto (fun u => (w u)⁻¹ - 1) atTop (𝓝 (-1)) := by
    simpa using (tendsto_inv₀_cobounded.comp hw).sub_const (1 : ℂ)
  apply tendsto_nhds_unique (hg.tendsto.comp hp)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  have hn : w u ≠ 0 := fun e => hu.ne' (by simpa [w] using congrArg Complex.im e)
  change _ = g ((w u)⁻¹ - 1)
  rw [hf _ (by simpa [eq_neg_iff_add_eq_zero] using hn)]
  simp [step, w]

end OMA.Aux_mse_2668341

open OMA.Aux_mse_2668341

theorem OMA.solution : type_of% @OMA.S_mse_2668341.main := by
  refine ⟨?_, special, by simp [julia, special], ?_⟩
  · intro D t ht
    refine ⟨isOpen_interior, isOpen_interior.isClosed_compl, fun _ => back, ?_⟩
    intro hs hc z hz
    exact not_congr ⟨back hz, forward ht hs hc hz⟩
  · rintro ⟨g, hg, hf⟩
    have e := OnePoint.coe_injective ((path hg hf 0).symm.trans (path hg hf 1))
    exact zero_ne_one (α := ℝ) (congrArg Complex.im e)
