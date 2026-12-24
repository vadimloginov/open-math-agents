import OMAStatements.S_fcc_or_hcp_one_switch_in_lennard_jones_exponents
import Mathlib
-- ID: fcc-or-hcp-one-switch-in-lennard-jones-exponents
-- UTC: 2026-12-24T10:48:34Z
-- SHA: 67672039b29df2d626042557a956fc05018e4c9a
-- Model: GPT-6
open OMA.S_fcc_or_hcp_one_switch_in_lennard_jones_exponents
-- Remaining step: control the logarithmic derivative of the ratio.
theorem OMA.partial_1 {s : ℝ} (hs : 3 < s)
    (q : ℤ × ℤ × ℤ → ℝ)
    (hq' : ∀ v, v ≠ 0 →
      (v.1:ℝ)^2 + (v.2.1:ℝ)^2 + (v.2.2:ℝ)^2 ≤ 100 * q v) :
    Summable (fun v => q v ^ (-s/2)) := by
  let f := fun i : ℤ => |(i:ℝ)| ^ (-(s/3)) + if i = 0 then (1:ℝ) else 0
  have hf : Summable f := (Real.summable_abs_int_rpow (b := s/3) (by linarith)).add
    (summable_of_ne_finset_zero (s := {0}) (by intro i hi; simp_all))
  have hp : 0 ≤ f := by intro i; change 0 ≤ f i; unfold f; split <;> positivity
  have h2 := hf.mul_of_nonneg hf hp hp
  have h3 := hf.mul_of_nonneg h2 hp (by intro i; exact mul_nonneg (hp _) (hp _))
  apply Summable.of_norm_bounded_eventually (h3.mul_left ((100:ℝ) ^ (s/2)))
  filter_upwards [Filter.eventually_cofinite_ne (0 : ℤ × ℤ × ℤ)] with v hv
  have H := hq' v hv
  have pos : 0 < q v := by
    by_contra! h
    have e : v.1 = 0 := by exact_mod_cast (show (v.1:ℝ) = 0 by nlinarith [sq_nonneg (v.2.1:ℝ), sq_nonneg (v.2.2:ℝ)])
    have d : v.2.1 = 0 := by exact_mod_cast (show (v.2.1:ℝ) = 0 by nlinarith [sq_nonneg (v.1:ℝ), sq_nonneg (v.2.2:ℝ)])
    have c : v.2.2 = 0 := by exact_mod_cast (show (v.2.2:ℝ) = 0 by nlinarith [sq_nonneg (v.1:ℝ), sq_nonneg (v.2.1:ℝ)])
    exact hv (Prod.ext e (Prod.ext d c))
  have unit : 1 ≤ 100 * q v := by
    apply le_trans _ H
    exact_mod_cast (show (1:ℤ) ≤ v.1^2 + v.2.1^2 + v.2.2^2 by
      have : v.1 ≠ 0 ∨ v.2.1 ≠ 0 ∨ v.2.2 ≠ 0 := by
        by_contra! h; exact hv (Prod.ext h.1 (Prod.ext h.2.1 h.2.2))
      rcases this with h|h|h <;> nlinarith [sq_pos_of_ne_zero h, sq_nonneg v.1, sq_nonneg v.2.1, sq_nonneg v.2.2])
  let r := (100 * q v) ^ (-s/6)
  have bound (i : ℤ) (hi : (i:ℝ)^2 ≤ 100 * q v) : r ≤ f i := by
    unfold r f
    split
    · exact le_add_of_nonneg_of_le (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos unit (by linarith))
    · rename_i h
      rw [add_zero, show -(s/3) = (↑(2:ℕ):ℝ) * (-s/6) by push_cast; ring,
        Real.rpow_natCast_mul (abs_nonneg _), sq_abs]
      exact Real.rpow_le_rpow_of_nonpos (sq_pos_of_ne_zero (by exact_mod_cast h)) hi (by linarith)
  have hr : 0 ≤ r := by unfold r; positivity
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos pos _)]
  calc
    _ = (100:ℝ) ^ (s/2) * (r * (r * r)) := by
      unfold r
      rw [← Real.rpow_add (by positivity : 0 < 100 * q v), ← Real.rpow_add (by positivity : 0 < 100 * q v),
        show -s/6 + (-s/6 + -s/6) = -s/2 by ring, Real.mul_rpow (by norm_num) pos.le,
        ← mul_assoc, ← Real.rpow_add (by norm_num : (0:ℝ) < 100)]
      ring_nf
      simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul (bound _ (by nlinarith [sq_nonneg (v.2.1:ℝ),sq_nonneg (v.2.2:ℝ)]))
        (mul_le_mul (bound _ (by nlinarith [sq_nonneg (v.1:ℝ),sq_nonneg (v.2.2:ℝ)]))
          (bound _ (by nlinarith [sq_nonneg (v.1:ℝ),sq_nonneg (v.2.1:ℝ)])) hr (hp _))
        (mul_nonneg hr hr) (hp _)

theorem OMA.partial_2 {s : ℝ} (hs : 3 < s) : 0 < Zf s ∧ 0 < Zh s := by
  let q := fun v : ℤ × ℤ × ℤ => (((v.1:ℝ)^2 + (v.2.1:ℝ)^2 + (v.2.2:ℝ)^2) / 2)
  have f := OMA.partial_1 hs q (by
    intro v _; unfold q; nlinarith [sq_nonneg (v.1:ℝ), sq_nonneg (v.2.1:ℝ), sq_nonneg (v.2.2:ℝ)])
  have h (e : ℝ) (he : e = 0 ∨ e = 1) :
      Summable (fun v => hq v e ^ (-s/2)) := by
    apply OMA.partial_1 hs (fun v => hq v e)
    intro v _
    have hz : (v.2.2:ℝ)^2 + e^2 ≤ 8 * ((v.2.2:ℝ) + e/2)^2 := by
      rcases he with rfl|rfl
      · nlinarith [sq_nonneg (v.2.2:ℝ)]
      have hh : (0:ℝ) ≤ (v.2.2:ℝ) * (v.2.2 + 1 : ℝ) := by
        exact_mod_cast (show 0 ≤ v.2.2 * (v.2.2+1) by
          rcases le_or_gt 0 v.2.2 with h|h
          · exact mul_nonneg h (by omega)
          · exact mul_nonneg_of_nonpos_of_nonpos h.le (by omega))
      nlinarith [sq_nonneg ((v.2.2:ℝ)+1)]
    have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    have E : e/(2*Real.sqrt 3) = Real.sqrt 3 * e/6 := by
      field_simp; nlinarith [congrArg (fun x : ℝ => x*e) sq]
    unfold hq
    rw [E, show Real.sqrt 3 / 2 * (v.2.1:ℝ) + Real.sqrt 3 * e / 6 =
      Real.sqrt 3 * ((v.2.1:ℝ)/2 + e/6) by ring, mul_pow, sq]
    have hy : (v.2.1:ℝ)^2 ≤ 8 * ((v.2.1:ℝ)/2 + e/6)^2 + e^2 := by
      nlinarith [sq_nonneg ((v.2.1:ℝ)+2*e/3), sq_nonneg e]
    have hx : (v.1:ℝ)^2 ≤ 2*((v.1:ℝ)+(v.2.1:ℝ)/2+e/2)^2 + (v.2.1:ℝ)^2 + e^2 := by
      nlinarith [sq_nonneg ((v.1:ℝ)+v.2.1+e), sq_nonneg ((v.2.1:ℝ)-e)]
    nlinarith [sq_nonneg ((v.1:ℝ)+(v.2.1:ℝ)/2+e/2), sq_nonneg ((v.2.1:ℝ)/2+e/6),
      sq_nonneg ((v.2.2:ℝ)+e/2)]
  have hn (v : ℤ × ℤ × ℤ) (e : ℝ) : 0 ≤ hq v e := by unfold hq; positivity
  constructor
  · unfold Zf
    apply Summable.tsum_pos _ _ (1,1,0)
    · norm_num [Even]
    · apply Summable.of_nonneg_of_le _ _ f
      · intro v; split <;> positivity
      · intro v; split
        · unfold q; positivity
        · exact le_rfl
    · intro v; split <;> positivity
  · unfold Zh
    apply add_pos_of_nonneg_of_pos
    · apply tsum_nonneg
      intro v; split
      · exact le_rfl
      · exact Real.rpow_nonneg (hn _ _) _
    · apply (h 1 (Or.inr rfl)).tsum_pos (fun v => Real.rpow_nonneg (hn v 1) _) (0,0,0)
      apply Real.rpow_pos_of_pos
      norm_num [hq]
      positivity

-- A decreasing elasticity crossing 1 suffices. The inequalities for these
-- particular lattice sums and differentiability still need proof.
theorem OMA.partial_3 (F H E : ℝ → ℝ)
    (df : ∀ s > 3, HasDerivAt Zf (F s) s)
    (dh : ∀ s > 3, HasDerivAt Zh (H s) s)
    (gt : ∀ s > 3, Zf s < Zh s)
    (eq : ∀ s > 3, E s = s * (H s / Zh s - F s / Zf s) / Real.log (ratio s))
    (cont : ContinuousOn E (Set.Ioi 3)) (anti : StrictAntiOn E (Set.Ioi 3))
    (cross : ∃ a b, 3 < a ∧ a ≤ b ∧ 1 < E a ∧ E b < 1) :
    type_of% @OMA.S_fcc_or_hcp_one_switch_in_lennard_jones_exponents.main := by
  obtain ⟨a,b,ha,hab,ea,eb⟩ := cross
  obtain ⟨m,hm,em⟩ := intermediate_value_Icc' hab
    (cont.mono (show Set.Icc a b ⊆ Set.Ioi 3 from fun x hx => ha.trans_le hx.1))
    (show (1:ℝ) ∈ Set.Icc (E b) (E a) from ⟨eb.le,ea.le⟩)
  have hm3 := ha.trans_le hm.1
  let g := fun s => Real.log (Zh s / Zf s) / s
  have lp (s : ℝ) (hs : 3 < s) : 0 < Real.log (ratio s) :=
    Real.log_pos ((one_lt_div (OMA.partial_2 hs).1).mpr (gt s hs))
  have D (s : ℝ) (hs : 3 < s) :
      HasDerivAt g ((E s - 1) * Real.log (ratio s) / s^2) s := by
    obtain ⟨p,q⟩ := OMA.partial_2 hs
    have d := (((dh s hs).div (df s hs) p.ne').log (div_pos q p).ne').div
      (hasDerivAt_id' s) (by linarith : s ≠ 0)
    convert d using 1 <;> try rfl
    rw [eq s hs, sub_mul, div_mul_cancel₀ _ (lp s hs).ne']
    unfold ratio
    simp only [Pi.div_apply]
    field_simp
  refine ⟨m,hm3,?_,?_⟩
  · apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
      (show ContinuousOn g _ from fun s hs => (D s hs.1).continuousAt.continuousWithinAt)
    rw [interior_Ioc]
    intro s hs
    rw [(D s hs.1).deriv]
    exact div_pos (mul_pos (sub_pos.mpr (em ▸ anti hs.1 hm3 hs.2 : 1 < E s))
      (lp s hs.1)) (sq_pos_of_pos (by linarith [hs.1]))
  · apply strictAntiOn_of_deriv_neg (convex_Ici _)
      (show ContinuousOn g (Set.Ici m) from fun s hs =>
        (D s (hm3.trans_le hs)).continuousAt.continuousWithinAt)
    rw [interior_Ici]
    intro s hs
    have h := hm3.trans (show m < s from hs)
    rw [(D s h).deriv]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (sub_neg.mpr ((anti hm3 h hs).trans_eq em)) (lp s h)) (sq_pos_of_pos (by linarith))
