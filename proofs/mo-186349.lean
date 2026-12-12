import OMAStatements.S_mo_186349
import Mathlib

-- Problem: mo-186349
-- Upstream: https://mathoverflow.net/questions/186349
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory Metric Filter Set
namespace OMA.Aux_mo_186349

theorem density {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (E : Set X) (s : ℝ) (hs : 0 < s)
    (H : ∃ c : ℝ, 0 < c ∧
          ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
            ∃ μ : Measure X,
              μ Set.univ < ENNReal.ofReal ε ∧
              ∀ x ∈ E, ∃ r : ℝ, 0 < r ∧ r < δ ∧
                ENNReal.ofReal (c * r ^ s) ≤ μ (Metric.closedBall x r)) :
    μH[s] E = 0 := by
  obtain ⟨c,hc,H⟩ := H
  obtain ⟨a, -, ha, ta⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose μ hm hb using fun n => H (a n) (ha n) (a n) (ha n)
  choose r hp hl he using fun n (x : E) => hb n x x.property
  choose u _ hd hu using fun n =>
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
      univ (fun x : E => (x : X)) (r n) (a n) (fun x _ => (hl n x).le) 4 (by norm_num)
  have : ∀ n, Countable (u n) := fun n =>
    ((hd n).countable_of_nonempty_interior fun x _ =>
      ⟨(x : X), mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ (hp n x))⟩).to_subtype
  let B := fun n (i : u n) => closedBall (i.val : X) (4 * r n i.val)
  have diam (n) (i : u n) : Metric.ediam (B n i) ≤ ENNReal.ofReal (8 * r n i.val) := by
    apply Metric.ediam_le
    intro x hx y hy
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    exact (dist_triangle_right x y (i.val : X)).trans (by
      linarith [mem_closedBall.mp hx, mem_closedBall.mp hy])
  apply le_antisymm _ bot_le
  refine (Measure.hausdorffMeasure_le_liminf_tsum (l := atTop) (ι := fun n => ↥(u n)) s E
    (fun n => ENNReal.ofReal (8 * a n)) ?_ B ?_ ?_).trans ?_
  · simpa using ENNReal.tendsto_ofReal (ta.const_mul 8)
  · exact Eventually.of_forall fun n i => (diam n i).trans
      (ENNReal.ofReal_le_ofReal (by linarith [hl n i.val]))
  · refine Eventually.of_forall fun n x hx => ?_
    obtain ⟨y,hy,h⟩ := hu n ⟨x,hx⟩ (mem_univ _)
    exact mem_iUnion.mpr ⟨⟨y,hy⟩, h (mem_closedBall_self (hp n ⟨x,hx⟩).le)⟩
  · let K := (8 : ℝ) ^ s / c
    have hk : 0 < K := by unfold K; positivity
    refine liminf_le_of_le (h := ?_)
    intro b hb'
    have ht := ENNReal.tendsto_ofReal (ta.const_mul K)
    simp only [mul_zero, ENNReal.ofReal_zero] at ht
    apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
    filter_upwards [hb'] with n hn
    refine hn.trans ?_
    calc
      _ ≤ ∑' i : u n, ENNReal.ofReal K * μ n (closedBall (i.val : X) (r n i.val)) := by
        apply ENNReal.tsum_le_tsum
        intro i
        refine (ENNReal.rpow_le_rpow (diam n i) hs.le).trans ?_
        refine le_trans ?_ (mul_le_mul_right (he n i.val) (ENNReal.ofReal K))
        have hi := hp n i.val
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hs.le, ← ENNReal.ofReal_mul hk.le,
          Real.mul_rpow (by norm_num) hi.le]
        unfold K
        field_simp
        exact le_rfl
      _ ≤ ENNReal.ofReal (K * a n) := by
        rw [ENNReal.tsum_mul_left, ← measure_iUnion, ENNReal.ofReal_mul hk.le]
        · exact mul_le_mul_right ((measure_mono (subset_univ _)).trans (hm n).le) _
        · exact fun i j hij => hd n i.property j.property (fun e => hij (Subtype.ext e))
        · exact fun _ => measurableSet_closedBall
theorem dyadic :
    (∀ (n q s C r : ℝ), 0 < q → n - q < s → 0 < C → 0 < r →
      r ^ ((s - (n - q)) / q) < (1 - (2 : ℝ) ^ (-((s - (n - q)) / q))) / (2 * C ^ (1 / q)) →
      ∀ (E : ℕ → ℝ), (∀ k : ℕ, 0 ≤ E k) →
        Summable (fun k : ℕ => (E k / ((2 : ℝ) ^ (-(k : ℤ)) * r) ^ (n - q)) ^ (1 / q)) →
        (1 / 2 : ℝ) ≤ ∑' k : ℕ, (E k / ((2 : ℝ) ^ (-(k : ℤ)) * r) ^ (n - q)) ^ (1 / q) →
        ∃ k : ℕ, C * ((2 : ℝ) ^ (-(k : ℤ)) * r) ^ s < E k) := by
  intro n q s C r hq hs hc hr hsmall E hE hsum hlo
  by_contra! h
  let a := (s - (n - q)) / q
  let z := (2 : ℝ) ^ (-a)
  have ha : 0 < a := div_pos (sub_pos.mpr hs) hq
  have hz : z < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos ha)
  have hg := (hasSum_geometric_of_lt_one (show 0 ≤ z by unfold z; positivity) hz).mul_left
    (C ^ (1 / q) * r ^ a)
  have bound : C ^ (1 / q) * r ^ a * (1 - z)⁻¹ < 1 / 2 := by
    rw [← div_eq_mul_inv, div_lt_iff₀ (sub_pos.mpr hz)]
    change r ^ a < (1 - z) / (2 * C ^ (1 / q)) at hsmall
    linarith [(lt_div_iff₀ (by positivity)).mp hsmall]
  apply bound.not_ge
  refine hlo.trans (hasSum_le ?_ hsum.hasSum hg)
  intro k
  let t := (2 : ℝ) ^ (-(k : ℤ)) * r
  have ht : 0 < t := by unfold t; positivity
  calc
    _ ≤ (C * t ^ s / t ^ (n - q)) ^ (1 / q) :=
      Real.rpow_le_rpow (div_nonneg (hE k) (by positivity))
        (div_le_div_of_nonneg_right (h k) (by positivity)) (by positivity)
    _ = C ^ (1 / q) * t ^ a := by
      rw [mul_div_assoc, ← Real.rpow_sub ht, Real.mul_rpow hc.le (by positivity),
        ← Real.rpow_mul ht.le, ← div_eq_mul_one_div]
    _ = _ := by
      unfold t z
      rw [Real.mul_rpow (by positivity) hr.le, zpow_neg, zpow_natCast,
        Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul (by norm_num),
        ← Real.rpow_mul_natCast (by norm_num), mul_comm (-a), mul_neg,
        Real.rpow_neg (by norm_num)]
      ring_nf
theorem annulus :
    (∀ (n q r R : ℝ), 1 < q → q < n → 0 < r → r < R →
      let α : ℝ := (n - q) / (q - 1)
      let D : ℝ := r ^ (-α) - R ^ (-α)
      let u' : ℝ → ℝ := fun t => -(α * t ^ (-α - 1)) / D
      0 < D ∧
      (∫ t in r..R, u' t) = -1 ∧
      (∫ t in r..R, |u' t| ^ q * t ^ (n - 1)) = α ^ (q - 1) * D ^ (-(q - 1)) ∧
      α ^ (q - 1) * r ^ (n - q) < α ^ (q - 1) * D ^ (-(q - 1))) := by
  intro n q r R hq hn hr hR a D u
  have hq' := sub_pos.mpr hq
  have ha : 0 < a := div_pos (sub_pos.mpr hn) hq'
  have eq : a * (q - 1) = n - q := div_mul_cancel₀ _ hq'.ne'
  have hD : 0 < D := sub_pos.mpr (Real.rpow_lt_rpow_of_neg hr hR (by linarith : -a < 0))
  have hi : (∫ t in r..R, t ^ (-a - 1)) = D / a := by
    rw [integral_rpow (Or.inr ⟨by linarith, by
      rw [uIcc_of_le hR.le]; exact fun h => hr.not_ge h.1⟩), sub_add_cancel]
    unfold D
    ring_nf
  refine ⟨hD, ?_, ?_, ?_⟩
  · unfold u
    rw [intervalIntegral.integral_div, intervalIntegral.integral_neg,
      intervalIntegral.integral_const_mul, hi]
    field_simp
  · calc
      _ = ∫ t in r..R, (a ^ q / D ^ q) * t ^ (-a - 1) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hR.le] at ht
        have hp := hr.trans_le ht.1
        dsimp only [u]
        rw [abs_div, abs_neg, abs_of_pos hD, abs_of_pos (by positivity : 0 < a * t ^ (-a - 1)),
          Real.div_rpow (by positivity) hD.le, Real.mul_rpow ha.le (by positivity),
          ← Real.rpow_mul hp.le]
        have he : t ^ ((-a - 1) * q) * t ^ (n - 1) = t ^ (-a - 1) := by
          rw [← Real.rpow_add hp]
          congr 1
          linarith only [eq]
        rw [← he]
        ring_nf
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, hi, Real.rpow_neg hD.le,
          Real.rpow_sub_one ha.ne', Real.rpow_sub_one hD.ne', inv_div]
        ring_nf
  · apply mul_lt_mul_of_pos_left _ (by positivity)
    have hlt : D < r ^ (-a) := sub_lt_self _ (Real.rpow_pos_of_pos (hr.trans hR) _)
    have h := Real.rpow_lt_rpow_of_neg hD hlt (neg_neg_of_pos hq')
    rwa [← Real.rpow_mul hr.le, neg_mul_neg, eq] at h

end OMA.Aux_mo_186349

open OMA.Aux_mo_186349

theorem OMA.solution : type_of% @OMA.S_mo_186349.main := by
  refine ⟨⟨?_, ?_⟩, dyadic, annulus⟩
  · intro X _ _ _ _ E s hs h
    exact density E s hs h
  · intro X _ _ _ _ E d h
    apply dimH_le
    intro s hs
    rw [ENNReal.coe_le_coe]
    by_contra! hds
    have hz := density E s (by exact_mod_cast (lt_of_le_of_lt (bot_le : (0 : NNReal) ≤ d) hds)) (h s hds)
    exact ENNReal.zero_ne_top (hz.symm.trans hs)
