import OMAStatements.S_mo_47862
import Mathlib

-- Problem: mo-47862
-- Upstream: https://mathoverflow.net/questions/47862
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Real Filter Topology Set OMA.S_mo_47862

namespace OMA.Aux_mo_47862

lemma join (g h : ℝ → ℝ) (hg : Continuous g) (hh : Continuous h) (c : ℝ) :
    ContinuousAt (splice g h c) c ↔ h c = g c := by
  constructor
  · intro H
    have e : splice g h c =ᶠ[𝓝[<] c] g := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact if_pos (show x < c from hx)
    have E := tendsto_nhds_unique (H.tendsto.mono_left nhdsWithin_le_nhds)
      ((hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' e.symm)
    simpa [splice] using E
  · intro E
    apply Continuous.continuousAt
    unfold splice
    apply Continuous.if _ hg hh
    change ∀ x ∈ frontier (Iio c), g x = h x
    simp [E]

noncomputable def r := Real.sqrt 2
noncomputable def a := π / r
noncomputable def b := r * π - π
noncomputable def X (t : ℝ) := 1 + 2 * cos t
noncomputable def F := splice (trigMap^[4]) (trigMap^[3]) switchPoint

lemma rr : r * r = 2 := Real.mul_self_sqrt (by norm_num)
lemma rp : 0 < r := by unfold r; positivity
lemma bounds : 1 < r ∧ r < 2 := by
  constructor <;> nlinarith [rr, rp]
lemma ra : r * a = π := mul_div_cancel₀ _ rp.ne'
lemma ha : 0 < a ∧ a < π := by
  unfold a
  exact ⟨div_pos pi_pos rp, (div_lt_iff₀ rp).2 (by nlinarith [bounds.1, pi_pos])⟩
lemma hb : 0 < b ∧ b < π := by
  unfold b
  constructor <;> nlinarith [bounds.1, bounds.2, pi_pos]
lemma fixb : π - r * b = b := by
  unfold b
  linear_combination -π * rr

lemma step {t : ℝ} (l : 0 ≤ t) (u : t ≤ π) :
    trigMap (X t) = X (π - r * t) := by
  unfold trigMap X r
  rw [show (1 + 2 * cos t - 1) / 2 = cos t by ring, arccos_cos l u, cos_pi_sub]
  ring

lemma orbit (t u : ℝ) (ht : 0 ≤ t) (ht' : t ≤ π)
    (hu : 0 ≤ u) (hu' : u ≤ π) (hv : 0 ≤ π - r * u)
    (e : X (π - r * t) = X u) :
    trigMap^[3] (X t) = X (b - 2 * u) := by
  change trigMap (trigMap (trigMap (X t))) = _
  rw [step ht ht', e, step hu hu', step hv (by nlinarith [rp])]
  rw [show π - r * (π - r * u) = -(b - 2 * u) by
        unfold b
        linear_combination u * rr]
  unfold X
  rw [cos_neg]

lemma center : trigMap^[3] switchPoint = X b := by
  change trigMap^[3] (X a) = _
  simpa using orbit a 0 ha.1.le ha.2.le le_rfl pi_pos.le (by simp [pi_pos.le]) (by rw [ra, sub_self])

lemma center4 : trigMap^[4] switchPoint = X b := by
  rw [Function.iterate_succ_apply', center, step hb.1.le hb.2.le, fixb]

lemma near (u : ℝ → ℝ) (hc : Continuous u) (hz : u a = 0) :
    ∀ᶠ t in 𝓝 a, 0 < t ∧ t < π ∧ u t < π ∧ 0 < π - r * u t ∧ 0 < b - 2 * u t := by
  have H : Continuous (fun t => π - r * u t) := by fun_prop
  have K : Continuous (fun t => b - 2 * u t) := by fun_prop
  exact (eventually_gt_nhds ha.1).and ((eventually_lt_nhds ha.2).and
    ((hc.continuousAt.eventually (gt_mem_nhds (hz.trans_lt pi_pos))).and
      ((H.continuousAt.eventually (lt_mem_nhds (by simpa [hz] using pi_pos))).and
       (K.continuousAt.eventually (lt_mem_nhds (by simpa [hz] using hb.1))))))

lemma left :
    (F ∘ X) =ᶠ[𝓝[<] a] fun t => X (b - 2 * (π - r * t)) := by
  filter_upwards [self_mem_nhdsWithin, (near (fun t => π - r * t)
    (by fun_prop) (by rw [ra, sub_self])).filter_mono nhdsWithin_le_nhds] with t ht H
  change t < a at ht
  obtain ⟨l, h, u, v, _⟩ := H
  have he : ¬ X t < switchPoint := by
    change ¬ X t < X a
    unfold X
    linarith [cos_lt_cos_of_nonneg_of_le_pi l.le ha.2.le ht]
  unfold Function.comp F splice
  rw [if_neg he]
  exact orbit t _ l.le h.le (by nlinarith [ra, rp]) u.le v.le rfl

lemma right :
    (F ∘ X) =ᶠ[𝓝[>] a] fun t => X (b + 4 * (t - a)) := by
  filter_upwards [self_mem_nhdsWithin, (near (fun t => r * t - π)
    (by fun_prop) (by rw [ra, sub_self])).filter_mono nhdsWithin_le_nhds] with t ht H
  change a < t at ht
  obtain ⟨l, h, u, v, w⟩ := H
  have he : X t < switchPoint := by
    change X t < X a
    unfold X
    linarith [cos_lt_cos_of_nonneg_of_le_pi ha.1.le h.le ht]
  have z : 0 ≤ r * t - π := by nlinarith [ra, rp]
  unfold Function.comp F splice
  rw [if_pos he, Function.iterate_succ_apply', orbit t _ l.le h.le z u.le v.le
    (by unfold X; rw [cos_sub_pi, cos_pi_sub]), step w.le (by linarith [hb.2])]
  congr 1
  linear_combination fixb + 2 * (t - a) * rr + 2 * r * ra

lemma dx (x : ℝ) : HasDerivAt X (2 * -sin x) x := by
  unfold X
  simpa using (((hasDerivAt_id' x).cos.const_mul 2).const_add 1)

lemma corner : ¬ DifferentiableAt ℝ F switchPoint := by
  intro hd
  change DifferentiableAt ℝ F (X a) at hd
  have D := hd.hasDerivAt.comp a (dx a)
  have E : (F ∘ X) a = X b := by
    change F switchPoint = _
    simp [F, splice, center]
  have L : HasDerivAt (fun t => X (b - 2 * (π - r * t))) (2 * -sin b * (2 * r)) a := by
    have d := ((((hasDerivAt_id' a).const_mul r).const_sub π).const_mul 2).const_sub b
    simpa [Function.comp_def, ra] using (dx _).comp a d
  have R : HasDerivAt (fun t => X (b + 4 * (t - a))) (2 * -sin b * 4) a := by
    have d := (((hasDerivAt_id' a).sub_const a).const_mul 4).const_add b
    simpa [Function.comp_def] using (dx _).comp a d
  have el := (uniqueDiffWithinAt_Iio a).eq_deriv _ D.hasDerivWithinAt
    (L.hasDerivWithinAt.congr_of_eventuallyEq left (by simpa only [ra, sub_self, mul_zero, sub_zero] using E))
  have er := (uniqueDiffWithinAt_Ioi a).eq_deriv _ D.hasDerivWithinAt
    (R.hasDerivWithinAt.congr_of_eventuallyEq right (by simpa using E))
  nlinarith [el.symm.trans er, sin_pos_of_pos_of_lt_pi hb.1 hb.2, bounds.2]

end OMA.Aux_mo_47862

open OMA.Aux_mo_47862

theorem OMA.solution : type_of% @OMA.S_mo_47862.main := by
  refine ⟨?_, ?_, corner⟩
  · intro f hf n c
    rw [join _ _ (hf.iterate n) (hf.iterate (n + 1)), Function.iterate_succ_apply']
  · have hc : Continuous trigMap := by unfold trigMap; fun_prop
    exact (join _ _ (hc.iterate 4) (hc.iterate 3) _).2 (center.trans center4.symm)
