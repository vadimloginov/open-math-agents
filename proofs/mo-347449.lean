import OMAStatements.S_mo_347449
import Mathlib

-- Problem: mo-347449
-- Upstream: https://mathoverflow.net/questions/347449
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_347449

open Set Filter Asymptotics
open scoped Topology

private theorem trajectory_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} {K r : ℝ} (hK : 0 ≤ K)
    (hf : ∀ s, HasDerivAt f (f' s) s)
    (hbound : ∀ s, ‖f s‖ < r → ‖f' s‖ ≤ K * ‖f s‖)
    (hinit : ‖f 0‖ * Real.exp K < r) :
    ∀ s ∈ Icc (0 : ℝ) 1, ‖f s‖ ≤ ‖f 0‖ * Real.exp K := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun s => (hf s).continuousAt
  have hgr (b : ℝ) (hb : b ∈ Icc (0 : ℝ) 1)
      (hin : ∀ s ∈ Ico (0 : ℝ) b, ‖f s‖ < r) : ‖f b‖ ≤ ‖f 0‖ * Real.exp K := by
    have h := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := f) (f' := f') (δ := ‖f 0‖) (K := K) (ε := 0)
      hc.continuousOn (fun s _ => (hf s).hasDerivWithinAt) le_rfl
      (fun s hs => by simpa only [add_zero] using hbound s (hin s hs))
      b (right_mem_Icc.mpr hb.1)
    rw [sub_zero, gronwallBound_ε0] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_of_le_one_right hK hb.2)) (norm_nonneg _))
  have hin : ∀ s ∈ Icc (0 : ℝ) 1, ‖f s‖ < r := by
    intro s hs
    by_contra! h
    -- Grönwall's bound up to the first exit puts that point strictly inside the ball.
    let bad : Set ℝ := Icc 0 1 ∩ {u | r ≤ ‖f u‖}
    have hcompact : IsCompact bad :=
      isCompact_Icc.inter_right (isClosed_le continuous_const hc.norm)
    obtain ⟨b, hb, hmin⟩ := hcompact.exists_isLeast ⟨s, hs, h⟩
    have hb' : ∀ u ∈ Ico (0 : ℝ) b, ‖f u‖ < r := by
      intro u hu
      by_contra! hbad
      exact (not_le_of_gt hu.2) (hmin ⟨⟨hu.1, hu.2.le.trans hb.1.2⟩, hbad⟩)
    exact (not_lt_of_ge hb.2) ((hgr b hb.1 hb').trans_lt hinit)
  exact fun s hs => hgr s hs fun u hu => hin u ⟨hu.1, hu.2.le.trans hs.2⟩

theorem derivative_at_one {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {v : E → E} {p : E} {A : E →L[ℝ] E} (hv : HasFDerivAt v A p) (hp : v p = 0)
    {φ : ℝ → E → E} (hφ₀ : ∀ x, φ 0 x = x)
    (hφ : ∀ x s, HasDerivAt (fun u => φ u x) (v (φ s x)) s) :
    HasFDerivAt (φ 1) (NormedSpace.exp A) p := by
  rw [hasFDerivAt_iff_isLittleO, isLittleO_iff]
  intro ε hε
  let K : ℝ := ‖A‖ + 1
  let C : ℝ := Real.exp K
  let η : ℝ := min 1 (ε / (C * C))
  have hK : 1 ≤ K := by dsimp [K]; linarith [norm_nonneg A]
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hC : 0 < C := Real.exp_pos _
  have hC₁ : 1 ≤ C := Real.one_le_exp hK₀.le
  have hη : 0 < η := lt_min zero_lt_one (div_pos hε (mul_pos hC hC))
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hηε : η * (C * C) ≤ ε :=
    (le_div_iff₀ (mul_pos hC hC)).mp (min_le_right _ _)
  have hevent : ∀ᶠ y in 𝓝 p, ‖v y - A (y - p)‖ ≤ η * ‖y - p‖ := by
    simpa only [hp, sub_zero] using (isLittleO_iff.mp hv.isLittleO hη)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hevent
  simp only [dist_eq_norm] at hball
  have hgrow (x : E) (hx : ‖x - p‖ * C < r) :
      ∀ s ∈ Icc (0 : ℝ) 1, ‖φ s x - p‖ ≤ ‖x - p‖ * C := by
    have hd (s : ℝ) : HasDerivAt (fun u => φ u x - p) (v (φ s x)) s :=
      (hφ x s).sub_const p
    have h := trajectory_bound (K := K) (r := r) hK₀.le hd
      (fun s hs => by
        have hrem := hball (show ‖φ s x - p‖ < r from hs)
        calc
          ‖v (φ s x)‖ ≤ ‖v (φ s x) - A (φ s x - p)‖ + ‖A (φ s x - p)‖ :=
            norm_le_norm_sub_add _ _
          _ ≤ η * ‖φ s x - p‖ + ‖A‖ * ‖φ s x - p‖ :=
            add_le_add hrem (A.le_opNorm _)
          _ ≤ K * ‖φ s x - p‖ := by
            dsimp only [K]
            rw [add_mul, add_comm (‖A‖ * ‖φ s x - p‖)]
            exact add_le_add
              (mul_le_mul_of_nonneg_right hη₁ (norm_nonneg (φ s x - p))) le_rfl)
      (by simpa only [hφ₀] using hx)
    simpa only [hφ₀] using h
  have hpfix : φ 1 p = p := by
    have h := hgrow p (by simpa only [sub_self, norm_zero, zero_mul] using hr)
      1 (right_mem_Icc.mpr zero_le_one)
    rw [sub_self, norm_zero, zero_mul] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  filter_upwards [Metric.ball_mem_nhds p (div_pos hr hC)] with x hx
  have hx' : ‖x - p‖ * C < r :=
    (lt_div_iff₀ hC).mp (by simpa only [Metric.mem_ball, dist_eq_norm] using hx)
  -- Compare the displaced trajectory with the solution of the linear ODE.
  let z : ℝ → E := fun s => NormedSpace.exp (s • A) (x - p)
  let w : ℝ → E := fun s => (φ s x - p) - z s
  have hz (s : ℝ) : HasDerivAt z (A (z s)) s := by
    simpa only [z, mul_apply_eq_comp, map_zero, add_zero] using
      (hasDerivAt_exp_smul_const' A s).clm_apply
        (hasDerivAt_const s (x - p))
  have hw (s : ℝ) : HasDerivAt w (v (φ s x) - A (z s)) s :=
    ((hφ x s).sub_const p).sub (hz s)
  have hw₀ : w 0 = 0 := by
    simp [w, z, hφ₀, NormedSpace.exp_zero]
  let δ : ℝ := η * (‖x - p‖ * C)
  have hδ : 0 ≤ δ := mul_nonneg hη.le (mul_nonneg (norm_nonneg _) hC.le)
  have hbound (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) :
      ‖v (φ s x) - A (z s)‖ ≤ K * ‖w s‖ + δ := by
    have htraj := hgrow x hx' s (Ico_subset_Icc_self hs)
    have hrem := hball (htraj.trans_lt hx')
    have hsplit : v (φ s x) - A (z s) = A (w s) + (v (φ s x) - A (φ s x - p)) := by
      simp only [w, map_sub]
      abel
    rw [hsplit]
    calc
      _ ≤ ‖A (w s)‖ + ‖v (φ s x) - A (φ s x - p)‖ := norm_add_le _ _
      _ ≤ ‖A‖ * ‖w s‖ + η * ‖φ s x - p‖ := add_le_add (A.le_opNorm _) hrem
      _ ≤ K * ‖w s‖ + δ :=
        add_le_add (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left htraj hη.le)
  have hwc : Continuous w := continuous_iff_continuousAt.mpr fun s => (hw s).continuousAt
  have hw₁ := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := w) (δ := 0) (K := K) (ε := δ) hwc.continuousOn
    (fun s _ => (hw s).hasDerivWithinAt) (by rw [hw₀, norm_zero]) hbound
    1 (right_mem_Icc.mpr zero_le_one)
  have hdiv : δ / K ≤ δ := (div_le_iff₀ hK₀).mpr (le_mul_of_one_le_right hδ hK)
  have herror : ‖w 1‖ ≤ ε * ‖x - p‖ := calc
    ‖w 1‖ ≤ δ / K * (C - 1) := by
      simpa only [sub_zero, gronwallBound_of_K_ne_0 hK₀.ne', mul_one, zero_mul, zero_add]
        using hw₁
    _ ≤ δ * C := mul_le_mul hdiv (sub_le_self _ zero_le_one)
      (sub_nonneg.mpr hC₁) hδ
    _ = (η * (C * C)) * ‖x - p‖ := by dsimp [δ]; ring
    _ ≤ ε * ‖x - p‖ := mul_le_mul_of_nonneg_right hηε (norm_nonneg _)
  simpa only [w, z, one_smul, hpfix] using herror

end OMA.Aux_mo_347449

theorem OMA.solution : type_of% @OMA.S_mo_347449.main := by
  intro E _ _ _ v hv p hp φ hφ₀ hφ t
  have hd : HasFDerivAt v (fderiv ℝ v p) p :=
    (hv.differentiable (by norm_num)).differentiableAt.hasFDerivAt
  have h := OMA.Aux_mo_347449.derivative_at_one
    (v := fun x => t • v x) (p := p) (φ := fun s x => φ (s * t) x)
    (hd.const_smul t) (by rw [hp, smul_zero])
    (fun x => by simpa only [zero_mul] using hφ₀ x)
    (fun x s => by
      have hs : HasDerivAt (fun u : ℝ => u * t) t s := by
        simpa only [one_mul] using (hasDerivAt_id' s).mul_const t
      exact (hφ x (s * t)).scomp s hs)
  simpa only [one_mul] using h
