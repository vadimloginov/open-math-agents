import OMAStatements.S_mo_409443
import Mathlib

-- Problem: mo-409443
-- Upstream: https://mathoverflow.net/questions/409443
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_409443.main := by
  intro r R l L a c u v e d hr hR hl hL hb he hd ha hc hu hv hedge hd' hz
  let F := fun x => a x * v x * (2 * e x * d x * u x + e x ^ 2 * v x) +
    c x * u x * (e x ^ 2 * u x)
  let K := 4 * L ^ 2 / (l ^ 2 * (R - r) ^ 2)
  have hp : 0 < L := hl.trans_le hL
  have ht : 0 < R - r := sub_pos.mpr hR
  have hk : L * (1 / (R - r)) ^ 2 ≤ l * K := by
    unfold K
    field_simp
    linarith
  have hf : ContinuousOn F (Set.Icc (-R) R) := by
    unfold F
    fun_prop
  have hi {s t : ℝ} (hst : s ≤ t) (hs : -R ≤ s) (ht' : t ≤ R) :
      IntervalIntegrable F MeasureTheory.volume s t :=
    (hf.mono (Set.Icc_subset_Icc hs ht')).intervalIntegrable_of_Icc hst
  have outer {s t : ℝ} (hst : s ≤ t) (hs : -R ≤ s) (ht' : t ≤ R) :
      -(l * K) * (∫ x in s..t, u x ^ 2) ≤ ∫ x in s..t, F x := by
    rw [← intervalIntegral.integral_const_mul]
    have sub := Set.Icc_subset_Icc hs ht'
    apply intervalIntegral.integral_mono_on hst _ (hi hst hs ht')
    · intro x hx
      obtain ⟨h1,h2,h3⟩ := hb x (sub hx)
      have h4 : 0 ≤ a x := hl.le.trans h1
      have h5 : d x ^ 2 ≤ (1 / (R - r)) ^ 2 := by
        simpa using pow_le_pow_left₀ (abs_nonneg _) (hd x (sub hx)) 2
      have h6 := mul_le_mul_of_nonneg_right
        ((mul_le_mul h2 h5 (sq_nonneg _) hp.le).trans hk) (sq_nonneg (u x))
      unfold F
      linarith only [h6, mul_nonneg h4 (sq_nonneg (e x * v x + d x * u x)),
        mul_nonneg h3 (sq_nonneg (e x * u x))]
    · exact (continuousOn_const.mul ((hu.mono sub).pow 2)).intervalIntegrable_of_Icc hst
  have hm : -r ≤ r := by linarith
  have hn := neg_le_neg hR.le
  have mid := hi hm hn hR.le
  have inner : l * (∫ x in (-r)..r, v x ^ 2) ≤ ∫ x in (-r)..r, F x := by
    rw [← intervalIntegral.integral_const_mul]
    have sub := Set.Icc_subset_Icc hn hR.le
    apply intervalIntegral.integral_mono_on hm _ mid
    · intro x hx
      obtain ⟨h1,_,h3⟩ := hb x (sub hx)
      unfold F
      rw [(he x hx).1, (he x hx).2]
      linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg (v x)),
        mul_nonneg h3 (sq_nonneg (u x))]
    · exact (continuousOn_const.mul ((hv.mono sub).pow 2)).intervalIntegrable_of_Icc hm
  have left := hi hn le_rfl (hm.trans hR.le)
  have right := hi hR.le (hn.trans hm) le_rfl
  change (∫ x in (-R)..R, F x) = 0 at hz
  rw [← intervalIntegral.integral_add_adjacent_intervals (left.trans mid) right,
    ← intervalIntegral.integral_add_adjacent_intervals left mid] at hz
  change _ ≤ K * _
  apply le_of_mul_le_mul_left _ hl
  linarith only [hz, inner, outer hn le_rfl (hm.trans hR.le),
    outer hR.le (hn.trans hm) le_rfl]
