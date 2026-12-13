import OMAStatements.S_mo_53360
import Mathlib

-- Problem: mo-53360
-- Upstream: https://mathoverflow.net/questions/53360
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Set TopologicalSpace Filter Topology OMA.S_mo_53360

theorem OMA.solution : type_of% @OMA.S_mo_53360.main := by
  constructor
  · intro U hU
    let := hU.locallyCompactSpace
    have hm : MetrizableSpace C(U, ℂ) := inferInstance
    refine ⟨?_, ?_, inferInstance, inferInstance, inferInstance⟩
    · let S : Set C(U, ℂ) := Holomorphic U
      have hs : IsClosed S := by
        apply isClosed_of_closure_subset
        intro f hf
        have hn : (𝓝[S] f).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hf
        have ht : TendstoLocallyUniformlyOn (fun g : C(U, ℂ) => extendMap g)
            (extendMap f) (𝓝[S] f) U := by
          rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
          have he (g : C(U, ℂ)) : (fun x : U => extendMap g x) = ⇑g := by
            funext x
            simp [extendMap]
          change TendstoLocallyUniformly (fun g : C(U, ℂ) => fun x : U => extendMap g x)
            (fun x : U => extendMap f x) _
          rw [show (fun g : C(U, ℂ) => fun x : U => extendMap g x) =
            (fun g : C(U, ℂ) => ⇑g) from funext he, he]
          exact (ContinuousMap.tendsto_iff_tendstoLocallyUniformly (f := f) (F := id)).mp
            (tendsto_id.mono_left nhdsWithin_le_nhds)
        exact ht.differentiableOn (eventually_mem_nhdsWithin) hU
      exact IsClosed.completeSpace_coe (s := S)
    · exact inferInstanceAs (MetrizableSpace ↥(Holomorphic U : Set C(U, ℂ)))
  intro U hU hc
  let := hU.locallyCompactSpace
  have hd (f : Holomorphic U) (z : U) :
      HasDerivAt (extendMap f.val) (deriv (extendMap f.val) z) z :=
    (DifferentiableOn.differentiableAt (show DifferentiableOn ℂ (extendMap f.val) U from
      f.property) (hU.mem_nhds z.property)).hasDerivAt
  have line (f g : Holomorphic U) (a : ℂ) (z : U) :
      deriv (extendMap (f + a • g).val) z =
        deriv (extendMap f.val) z + a * deriv (extendMap g.val) z := by
    apply HasDerivAt.deriv
    apply ((hd f z).add ((hd g z).const_mul a)).congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds z.property] with x hx
    simp [extendMap, hx]
  have constD (f : Holomorphic U) (c : ℂ) (h : ∀ z : U, f.val z = c) (z : U) :
      deriv (extendMap f.val) z = 0 := by
    apply HasDerivAt.deriv
    apply (hasDerivAt_const (z : ℂ) c).congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds z.property] with x hx
    simp [extendMap, hx, h]
  constructor
  · intro hclosed
    let i : C(U, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
    have hi (x : ℂ) (hx : x ∈ U) : HasDerivAt (extendMap i) 1 x := by
      apply (hasDerivAt_id x).congr_of_eventuallyEq
      filter_upwards [hU.mem_nhds hx] with y hy
      simp [extendMap, hy, i]
    let g : Holomorphic U := ⟨i, fun x hx => (hi x hx).differentiableAt.differentiableWithinAt⟩
    have hz := constD 0 0 (fun _ => rfl)
    have ht : Tendsto (fun a : ℂ => (0 : Holomorphic U) + a • g) (𝓝[≠] 0) (𝓝 0) := by
      have h : Continuous (fun a : ℂ => a • g) := continuous_id.smul continuous_const
      simpa only [ContinuousWithinAt, zero_smul, zero_add] using h.continuousWithinAt (x := 0) (s := {0}ᶜ)
    have h0 : (0 : Holomorphic U) ∈ Conformal U := by
      apply hclosed.mem_of_tendsto ht
      filter_upwards [self_mem_nhdsWithin] with a ha
      intro z
      rw [line, hz, show deriv (extendMap g.val) z = 1 from (hi z z.property).deriv,
        zero_add, mul_one]
      exact ha
    obtain ⟨x, hx⟩ := hc.nonempty
    exact h0 ⟨x, hx⟩ (hz _)
  · intro f hf g
    constructor
    · intro hall
      have he : EqOn (deriv (extendMap g.val)) 0 U := by
        intro x hx
        change deriv (extendMap g.val) x = 0
        by_contra hn
        apply hall (-deriv (extendMap f.val) x / deriv (extendMap g.val) x) ⟨x, hx⟩
        rw [line]
        simp [div_mul_cancel₀ _ hn]
      obtain ⟨c, h⟩ := hU.exists_is_const_of_deriv_eq_zero hc.isPreconnected g.property he
      exact ⟨c, fun z => by simpa [extendMap] using h z z.property⟩
    · rintro ⟨c, h⟩ a z
      rw [line, constD g c h, mul_zero, add_zero]
      exact hf z
