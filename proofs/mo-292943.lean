import OMAStatements.S_mo_292943
import Mathlib

-- Problem: mo-292943
-- Upstream: https://mathoverflow.net/questions/292943
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory Set intervalIntegral OMA.S_mo_292943

theorem OMA.solution : type_of% @OMA.S_mo_292943.main := by
  intro L t a b c d e w v hL ht ha hc ax cx hw hF hT hZ cw cv wave trace bc
  let F := fun s x => a s x * b s x + c s x * e s x
  have swap : (∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..L, F s x) =
      ∫ x in (0 : ℝ)..L, ∫ s in (0 : ℝ)..t, F s x := by
    simp_rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le hL]
    apply MeasureTheory.integral_integral_swap (f := F)
    rw [Measure.prod_restrict]
    exact (hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have space : (∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..L, F s x) =
      ∫ s in (0 : ℝ)..t, -(w s * v s) - w s ^ 2 := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht]
    intro s hs
    have H : ContinuousOn (F s) (Icc 0 L) :=
      hF.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨hs, hx⟩)
    dsimp only
    rw [integral_eq_sub_of_hasDerivAt (f := fun x => a s x * c s x)
      _ (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hL] : ContinuousOn (F s) (uIcc 0 L)))]
    · rw [(trace s hs).1, (trace s hs).2]
      linear_combination w s * bc s hs
    · rw [uIcc_of_le hL]
      intro x hx
      convert (ax s hs x hx).mul (cx s hs x hx) using 1 <;> try rfl
      dsimp [F]
      rw [wave s hs x hx]
      ring
  have time : (∫ x in (0 : ℝ)..L, ∫ s in (0 : ℝ)..t, F s x) =
      ∫ x in (0 : ℝ)..L, (1/2 : ℝ) * ((a t x ^ 2 + c t x ^ 2) -
        (a 0 x ^ 2 + c 0 x ^ 2)) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hL]
    intro x hx
    have H : ContinuousOn (fun s => F s x) (Icc 0 t) :=
      hF.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hs => ⟨hs, hx⟩)
    dsimp only
    rw [integral_eq_sub_of_hasDerivAt (f := fun s => (1/2 : ℝ) * (a s x ^ 2 + c s x ^ 2))
      _ (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le ht] :
        ContinuousOn (fun s => F s x) (uIcc 0 t)))]
    · ring
    · rw [uIcc_of_le ht]
      intro s hs
      convert (((ha s hs x hx).pow 2).add ((hc s hs x hx).pow 2)).const_mul (1/2 : ℝ) using 1 <;> first | rfl | ring
  have wall : (∫ s in (0 : ℝ)..t, w s * v s) =
      (1/2 : ℝ) * w t ^ 2 - (1/2 : ℝ) * w 0 ^ 2 := by
    apply integral_eq_sub_of_hasDerivAt (f := fun s => (1/2 : ℝ) * w s ^ 2)
    · rw [uIcc_of_le ht]
      intro s hs
      convert ((hw s hs).pow 2).const_mul (1/2 : ℝ) using 1 <;> first | rfl | ring
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ht]
      exact cw.mul cv
  rw [← uIcc_of_le ht] at cw cv
  rw [← uIcc_of_le hL] at hT hZ
  rw [space, time, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hT.intervalIntegrable hZ.intervalIntegrable,
    intervalIntegral.integral_sub (f := fun s => -(w s * v s)) (g := fun s => w s ^ 2) (cw.mul cv).neg.intervalIntegrable (cw.pow 2).intervalIntegrable,
    intervalIntegral.integral_neg, wall] at swap
  unfold coupledEnergy
  have pos : 0 ≤ ∫ s in (0 : ℝ)..t, w s ^ 2 :=
    intervalIntegral.integral_nonneg ht (fun s _ => sq_nonneg (w s))
  constructor <;> linarith
