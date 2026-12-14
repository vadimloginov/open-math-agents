import OMAStatements.S_mo_425228
import Mathlib

-- Problem: mo-425228
-- Upstream: https://mathoverflow.net/questions/425228
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_425228
open OMA.S_mo_425228 Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

abbrev F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Unit) :=
  Filtration.const _ _ le_rfl
noncomputable abbrev μ := Measure.dirac ()

lemma lower (X : Process Unit) (t s : ℝ≥0) :
    edist (X t ()) (X s ()) ≤ hardyNorm 1 F μ X := by
  apply le_iInf
  intro d
  have hz (u : ℝ≥0) : d.M u () = 0 := by
    obtain ⟨τ,hτ,hm⟩ := d.localM.2.2
    rw [μ, ae_dirac_eq] at hτ
    obtain ⟨n,hn⟩ := (show ∀ᶠ n in atTop, (u : WithTop ℝ≥0) ≤ τ n () from
      (show Monotone (fun n => τ n ()) ∧ _ from hτ).2 u).exists
    have H := (hm n).2.setIntegral_eq (show (0 : ℝ≥0) ≤ u from bot_le) MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ, integral_dirac, integral_dirac,
      stoppedProcess_eq_of_le (le_trans (WithTop.coe_le_coe.mpr (show (0 : ℝ≥0) ≤ u from bot_le)) hn),
      stoppedProcess_eq_of_le hn] at H
    rw [← H]
    simpa [μ, ae_dirac_eq] using d.initial
  have he : ∀ u, X u () = d.A u () := by
    simpa [μ, ae_dirac_eq, hz] using d.decomposition
  rw [lintegral_dirac, div_one, ENNReal.rpow_one, ENNReal.rpow_one, he, he]
  exact le_trans (eVariationOn.edist_le (fun u => d.A u ()) (mem_univ t) (mem_univ s))
    (le_trans le_add_self le_add_self)

noncomputable def jump (a t : ℝ≥0) : ℝ := if a ≤ t then 1 else 0

lemma step (a : ℝ≥0) : ∃ X : HardyProcess 1 F μ, ∀ t, X.val t () = jump a t := by
  have hm : Monotone (jump a) := by
    intro x y h
    unfold jump
    split_ifs <;> norm_num
    all_goals order
  have hb := (hm.monotoneOn univ).boundedVariationOn (C := 1) (by
    intro x _
    unfold jump
    split <;> norm_num)
  let X : Process Unit := fun t _ => jump a t
  have ha : Adapted F X := fun _ => measurable_const
  let d : Decomposition F μ X := {
    M := 0
    A := X
    q := 0
    localM := by
      refine ⟨fun _ => measurable_const, Eventually.of_forall fun _ =>
        ⟨fun _ => continuousWithinAt_const, fun _ _ => ⟨0, tendsto_const_nhds⟩⟩,
        fun _ _ => ⊤, Eventually.of_forall fun _ =>
        ⟨monotone_const, fun _ => Eventually.of_forall fun _ => le_top⟩, fun _ => ⟨?_, ?_⟩⟩
      · intro i
        simp
      · exact martingale_zero (E := ℝ) F μ
    initial := Eventually.of_forall fun _ => rfl
    adaptedA := ha
    variationA := Eventually.of_forall fun _ => hb.locallyBoundedVariationOn
    decomposition := Eventually.of_forall fun _ _ => (zero_add _).symm
    quadraticVariation := by
      intro k ε hε
      simp [sumSquaredIncrements, not_le.mpr hε] }
  refine ⟨⟨X, ha, Eventually.of_forall fun _ => ?_, ?_⟩, fun _ => rfl⟩
  · constructor
    · intro t
      by_cases h : a ≤ t
      · apply tendsto_const_nhds.congr'
        filter_upwards [self_mem_nhdsWithin] with x hx
        simp [X, jump, h, h.trans (mem_Ici.mp hx)]
      · apply tendsto_const_nhds.congr'
        filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_of_not_ge h))] with x hx
        simp [X, jump, h, hx]
    · intro t _
      by_cases h : a < t
      · refine ⟨1, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with x hx
        simp [X, jump, hx.le]
      · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [self_mem_nhdsWithin] with x hx
        simp [X, jump, not_le.mpr ((mem_Iio.mp hx).trans_le (le_of_not_gt h))]
  · apply ne_of_lt
    refine lt_of_le_of_lt (iInf_le _ d) ?_
    simp [μ, d, totalVariation, X, ENNReal.add_lt_top, hb.lt_top]

lemma point (f : ℝ≥0 → ℕ → ℝ) :
    ∃ a, ∀ U ∈ 𝓝 (f a), ∃ s < a, f s ∈ U := by
  obtain ⟨B,hB,_,hb⟩ := TopologicalSpace.exists_countable_basis (ℕ → ℝ)
  let bad := ⋃ U ∈ B, {x | x ∈ f ⁻¹' U ∧ 𝓝[(f ⁻¹' U) ∩ Iio x] x = ⊥}
  have hc : bad.Countable := hB.biUnion fun _ _ => countable_setOfPred_isolated_left_within
  have hex : ∃ a, a ∉ bad := by
    by_contra! h
    have H : (Icc (0 : ℝ) 1).Countable := by
      apply (hc.image (fun x => (x : ℝ))).mono
      exact fun x hx => ⟨x.toNNReal, h _, Real.coe_toNNReal _ hx.1⟩
    simpa using H.measure_zero volume
  obtain ⟨a,ha⟩ := hex
  refine ⟨a, fun U hU => ?_⟩
  obtain ⟨V,hV,hav,hsub⟩ := hb.mem_nhds_iff.mp hU
  have : (𝓝[(f ⁻¹' V) ∩ Iio a] a).NeBot :=
    ⟨fun he => ha (mem_iUnion₂.mpr ⟨V,hV,hav,he⟩)⟩
  obtain ⟨s,hs⟩ := (eventually_mem_nhdsWithin (a := a) (s := (f ⁻¹' V) ∩ Iio a)).exists
  exact ⟨s,hs.2,hsub hs.1⟩

end OMA.Aux_mo_425228

open OMA.Aux_mo_425228 OMA.S_mo_425228 Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_425228.main) := by
  intro H
  obtain ⟨_,e,he⟩ := H 1 (by constructor <;> norm_num) Unit _ F μ inferInstance
  let f : ℝ≥0 → ℕ → ℝ := fun t i => (e i).val t ()
  obtain ⟨a,ha⟩ := point f
  obtain ⟨X,hX⟩ := step a
  obtain ⟨c,⟨_,hc⟩,_⟩ := he X
  obtain ⟨n,hn⟩ := (hc.eventually (gt_mem_nhds
    (show (0 : ℝ≥0∞) < ENNReal.ofReal (1/2) by positivity))).exists
  let g : (ℕ → ℝ) → ℝ := fun y => ∑ i ∈ Finset.range n, c i * y i
  have hg : Continuous g := by unfold g; fun_prop
  obtain ⟨s,hs,hg'⟩ := ha (g ⁻¹' Ioi (g (f a) - 1/2))
    (hg.continuousAt.preimage_mem_nhds (lt_mem_nhds (by linarith)))
  change g (f a) - 1/2 < g (f s) at hg'
  have h := lt_of_le_of_lt (lower (fun t ω => X.val t ω -
    ∑ i ∈ Finset.range n, c i * (e i).val t ω) a s) (mem_Iio.mp hn)
  change edist (X.val a () - g (f a)) (X.val s () - g (f s)) < ENNReal.ofReal (1/2) at h
  rw [hX, hX, edist_dist, Real.dist_eq, ENNReal.ofReal_lt_ofReal_iff (by norm_num)] at h
  simp only [jump, if_pos le_rfl, if_neg (not_le.mpr hs)] at h
  linarith [(abs_lt.mp h).2]
