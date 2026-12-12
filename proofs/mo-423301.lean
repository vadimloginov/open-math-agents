import OMAStatements.S_mo_423301
import Mathlib

-- Problem: mo-423301
-- Upstream: https://mathoverflow.net/questions/423301
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory Set intervalIntegral

theorem OMA.solution : type_of% @OMA.S_mo_423301.main := by
  intro R t p pt b σ q d a ρ f g k hR ht hf0 df dg cg ck dp du dq dv cq cd ca cp he hi hb
  have cf : ContinuousOn f (Icc 0 R) :=
    fun x hx => (df x hx).continuousAt.continuousWithinAt
  have c : ContinuousOn (fun z : ℝ × ℝ => f z.2 * pt z.1 z.2)
      (Icc 0 t ×ˢ Icc 0 R) :=
    (cf.comp continuous_snd.continuousOn (fun _ hz => hz.2)).mul cp
  trans ∫ x in (0 : ℝ)..R, ∫ s in (0 : ℝ)..t, f x * pt s x
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le hR]
    intro x hx
    have ct : ContinuousOn (fun s => f x * pt s x) (Icc 0 t) :=
      c.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hs => ⟨hs, hx⟩)
    dsimp only
    rw [integral_eq_sub_of_hasDerivAt (f := fun s => f x * p s x) _
      (ct.intervalIntegrable_of_Icc ht), hi x hx, mul_sub]
    rw [uIcc_of_le ht]
    exact fun s hs => (dp s hs x hx).const_mul _
  trans ∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..R, f x * pt s x
  · simp only [integral_of_le ht, integral_of_le hR]
    symm
    refine integral_integral_swap (f := fun s x => f x * pt s x) ?_
    rw [Measure.prod_restrict]
    exact (c.integrableOn_compact (μ := volume.prod volume)
      (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  intro s hs
  let u := fun x => σ s x ^ 2 * p s x
  let v := fun x => b s x * p s x
  have cu : ContinuousOn u (Icc 0 R) :=
    fun x hx => (du s hs x hx).continuousAt.continuousWithinAt
  have cv : ContinuousOn v (Icc 0 R) :=
    fun x hx => (dv s hs x hx).continuousAt.continuousWithinAt
  have cl : ContinuousOn (fun x => f x * pt s x) (Icc 0 R) :=
    c.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨hs, hx⟩)
  have cr : ContinuousOn (fun x => g x * v x + k x * u x / 2) (Icc 0 R) :=
    (cg.mul cv).add ((ck.mul cu).div_const _)
  trans ∫ x in (0 : ℝ)..R, g x * v x + k x * u x / 2
  · apply sub_eq_zero.mp
    rw [← intervalIntegral.integral_sub (cl.intervalIntegrable_of_Icc hR)
      (cr.intervalIntegrable_of_Icc hR)]
    let F := fun x => (f x * q s x - g x * u x) / 2 - f x * v x
    rw [integral_eq_sub_of_hasDerivAt (f := F) (f' := fun x => f x * pt s x - (g x * v x + k x * u x / 2)) _
      ((cl.sub cr).intervalIntegrable_of_Icc hR)]
    · simp [F, u, v, hf0, (hb s hs).1, (hb s hs).2.1, (hb s hs).2.2]
    rw [uIcc_of_le hR]
    intro x hx
    have D := ((((df x hx).mul (dq s hs x hx)).sub
      ((dg x hx).mul (du s hs x hx))).div_const 2).sub ((df x hx).mul (dv s hs x hx))
    convert D using 1 <;> try rfl
    dsimp [u, v]
    rw [he s hs x hx]
    ring
  apply intervalIntegral.integral_congr
  intro x _
  dsimp [u, v]
  ring
