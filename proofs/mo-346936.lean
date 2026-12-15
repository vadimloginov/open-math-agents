import OMAStatements.S_mo_346936
import Mathlib

-- Problem: mo-346936
-- Upstream: https://mathoverflow.net/questions/346936
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_346936
open OMA.S_mo_346936 MeasureTheory Filter Set
open scoped Topology Manifold ContDiff Real

lemma glue (n : ℕ) : TraceComposition n := by
  classical
  intro H _ I P _ _ _ X Y Z _ _ _ _ _ _ μ D E L R s m t hD hE cover null hs hm ht f g
  constructor
  · rintro ⟨w, hw, hl, hr, hb, hf, hg⟩
    exact ⟨⟨w ∘ m, hb⟩, ⟨w, hw.mono subset_union_left, hl, hf, rfl⟩,
      w, hw.mono subset_union_right, hr, rfl, hg⟩
  rintro ⟨b, ⟨u, hu, hl, hf, hub⟩, v, hv, hr, hvb, hg⟩
  let w := D.piecewise u v
  have wu : EqOn w u D := fun p hp => if_pos hp
  have wv : EqOn w v E := by
    intro p hp
    by_cases hd : p ∈ D
    · rw [wu hd]
      obtain ⟨y, rfl⟩ := show p ∈ range m from hm.symm ▸ (show p ∈ D ∩ E from ⟨hd, hp⟩)
      exact congrFun (hub.trans hvb.symm) y
    exact if_neg hd
  have off : ∀ᵐ p ∂μ, p ∉ D ∩ E := by simpa only [ae_iff, not_not, ofPred_mem_eq] using null
  have wb : w ∘ m = b.val := by
    rw [← hub]
    funext y
    exact wu (show m y ∈ D ∩ E by rw [← hm]; exact mem_range_self y).1
  refine ⟨w, (hu.congr wu).union_of_isClosed (hv.congr wv) hD hE, ?_, ?_, wb.symm ▸ b.property,
    (funext fun x => wu (hs (mem_range_self x))).trans hf,
    (funext fun z => wv (ht (mem_range_self z))).trans hg⟩
  · unfold Satisfies at hl ⊢
    filter_upwards [off, hl] with p hp h
    intro hd
    have eq : w =ᶠ[𝓝 p] u := by
      filter_upwards [hE.isOpen_compl.eventually_mem (show p ∈ Eᶜ from fun he => hp ⟨hd, he⟩)] with q hq
      exact wu ((show q ∈ D ∪ E by rw [cover]; trivial).resolve_right hq)
    exact ⟨(h hd).1.congr_of_eventuallyEq eq, (Germ.coe_eq.mpr eq).symm ▸ (h hd).2⟩
  · unfold Satisfies at hr ⊢
    filter_upwards [off, hr] with p hp h
    intro he
    have eq : w =ᶠ[𝓝 p] v := by
      filter_upwards [hD.isOpen_compl.eventually_mem (show p ∈ Dᶜ from fun hd => hp ⟨hd, he⟩)] with q hq
      exact if_neg hq
    exact ⟨(h he).1.congr_of_eventuallyEq eq, (Germ.coe_eq.mpr eq).symm ▸ (h he).2⟩

lemma obstruction (n : ℕ) : ClassicalObstruction n := by
  intro M _ _ ne
  let z : Trace n M := ⟨fun _ => 0, contMDiff_const⟩
  let g : Trace n M := ⟨fun _ => -1, contMDiff_const⟩
  refine ⟨z, z, g, ?_, ?_, ?_⟩
  · refine ⟨fun _ _ => 0, fun _ _ => 0, continuousOn_const, continuousOn_const,
      fun _ _ => contMDiff_const, ?_, rfl, rfl⟩
    intro t _ x
    exact ⟨hasDerivAt_const t 0, by simpa using hasDerivAt_const t (0 : ℝ)⟩
  · refine ⟨fun t _ => Real.cos t, fun t _ => -Real.sin t,
      (Real.continuous_cos.comp continuous_fst).continuousOn, (Real.continuous_sin.comp continuous_fst).neg.continuousOn,
      fun _ _ => contMDiff_const, fun t _ _ => ⟨Real.hasDerivAt_cos t,
        (Real.hasDerivAt_sin t).neg⟩, ?_, ?_⟩
    · simp [z]
    · simp [g]
  rintro ⟨u, v, hu, hv, _, hd, ha, hb⟩
  obtain ⟨x⟩ := ne
  let F := fun t => u t x * Real.cos t - v t x * Real.sin t
  have maps : MapsTo (fun t => (t, x)) (Icc 0 π) (Icc 0 π ×ˢ (univ : Set M)) :=
    fun _ ht => ⟨ht, mem_univ _⟩
  have hc : ContinuousOn F (Icc 0 π) := by
    have h := (continuous_id.prodMk (continuous_const (y := x))).continuousOn
      (s := Icc (0 : ℝ) π)
    exact ((hu.comp h maps).mul Real.continuous_cos.continuousOn).sub
      ((hv.comp h maps).mul Real.continuous_sin.continuousOn)
  have hF : ∀ t ∈ Ioo 0 π, HasDerivAt F 0 t := by
    intro t ht
    obtain ⟨du, dv⟩ := hd t ht x
    convert (du.mul (Real.hasDerivAt_cos t)).sub (dv.mul (Real.hasDerivAt_sin t)) using 1
    all_goals first | rfl | ring
  obtain ⟨_, _, he⟩ := exists_hasDerivAt_eq_slope F (fun _ => 0) Real.pi_pos hc hF
  simp [F, ha, hb, z, g] at he
  exact Real.pi_ne_zero he.symm

end OMA.Aux_mo_346936

theorem OMA.solution : type_of% @OMA.S_mo_346936.main := by
  exact fun n => ⟨OMA.Aux_mo_346936.glue n, OMA.Aux_mo_346936.obstruction n⟩
