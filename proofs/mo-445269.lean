import OMAStatements.S_mo_445269
import Mathlib

-- Problem: mo-445269
-- Upstream: https://mathoverflow.net/questions/445269
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open BoxIntegral BoxIntegral.IntegrationParams

theorem OMA.solution : type_of% @OMA.S_mo_445269.main := by
  classical
  intro n E _ _ _ f Df S C Δ hconv hclosed hne hs hc hd hm hb
  obtain ⟨c, hcm⟩ := hne
  let I : Box (Fin (n+1)) := ⟨0, 1, fun _ => zero_lt_one⟩
  have hIcc : Box.Icc I = Set.pi Set.univ fun _ : Fin (n + 1) => Set.Icc (0 : ℝ) 1 := by
    rw [Box.Icc_def, Set.pi_univ_Icc]
    rfl
  rw [← hIcc] at hc hd hm hb
  let A : (Fin (n+1) → ℝ) →L[ℝ] (Fin (n+1) → E) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+1) => ℝ) 0).smulRight
      (Pi.single 0 c)
  let D := fun x => if x ∈ S then A else Df x
  have H := hasIntegral_GP_divergence_of_forall_hasDerivWithinAt I f D
    (S ∩ I.Icc) (hs.mono Set.inter_subset_left)
    (fun x hx => hc x hx.2) (by
      intro x hx
      have h : x ∉ S := fun h => hx.2 ⟨h, hx.1⟩
      simp only [D, if_neg h]
      exact hd x ⟨hx.1, h⟩)
  have flux : ∀ i : Fin (n+1),
      integral (I.face i) GP (fun y => f (i.insertNth (I.upper i) y) i)
        BoxAdditiveMap.volume -
      integral (I.face i) GP (fun y => f (i.insertNth (I.lower i) y) i)
        BoxAdditiveMap.volume = Δ i := by
    intro i
    have hi : ContinuousOn (fun x => f x i) I.Icc :=
      (continuous_apply i).comp_continuousOn hc
    have hi' : ∀ t ∈ Set.Icc (I.lower i) (I.upper i),
        BoxIntegral.Integrable (I.face i) GP (fun y => f (i.insertNth t y) i)
          BoxAdditiveMap.volume :=
      fun t ht => integrable_of_continuousOn _ (Box.continuousOn_face_Icc hi ht)
        MeasureTheory.volume
    rw [← integral_sub (hi' _ (Set.right_mem_Icc.mpr (I.lower_le_upper i)))
      (hi' _ (Set.left_mem_Icc.mpr (I.lower_le_upper i)))]
    apply HasIntegral.integral_eq
    refine (hasIntegral_congr _ _ (f₂ := fun _ => Δ i) ?_ (Set.eqOn_refl _ _) _).mpr ?_
    · intro y hy
      have h0 := hb i _ (Box.mapsTo_insertNth_face_Icc (I := I)
        (Set.left_mem_Icc.mpr (I.lower_le_upper i)) hy)
      simpa [Fin.update_insertNth, I] using h0
    · simpa only [BoxAdditiveMap.volume_apply, Box.face_upper, Box.face_lower, I,
        Pi.one_apply, Pi.zero_apply, sub_zero, Finset.prod_const_one, one_smul] using
        (hasIntegral_const (I := I.face i) (l := GP) (vol := BoxAdditiveMap.volume) (Δ i))
  simp_rw [flux] at H
  apply hclosed.mem_of_tendsto H.tendsto
  refine (GP.eventually_isPartition I).mono fun π hp => ?_
  simp only [integralSum, BoxAdditiveMap.volume_apply]
  apply hconv.sum_mem
  · exact fun J _ => Finset.prod_nonneg fun j _ => sub_nonneg.mpr (J.lower_le_upper j)
  · have hw := (MeasureTheory.volume : MeasureTheory.Measure (Fin (n+1) → ℝ)).toBoxAdditive.sum_partition_boxes
      le_top hp
    simpa only [Box.volume_apply, I, Pi.one_apply, Pi.zero_apply, sub_zero,
      Finset.prod_const_one] using hw
  · intro J _
    by_cases h : π.tag J ∈ S
    · simp [D, h, A, Pi.single_apply, hcm]
    · have := hm _ ⟨π.tag_mem_Icc J, h⟩
      simpa only [D, if_neg h, Pi.basisFun_apply] using this
